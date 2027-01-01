/**
 * The elements of ONE JSON array read from a byte stream a few thousand at a time, never the whole text and never the whole
 * parsed value (lib/leanstats.ts: the database's lists of steps and of solutions are 15 to 25 MB of JSON and several times
 * that once parsed, which is what the minute job could not hold beside the ledger). Only the array's own commas and its
 * closing bracket are looked for; each group of whole elements is given to JSON.parse as it is, so a row is exactly what
 * JSON.parse of the whole text would have made of it.
 * A stream that ends before the array is closed THROWS (a read that was cut must never look like a short list).
 */
export class RowReader {
  static readonly AT_ONCE = 262_144;
  private carry: Uint8Array | null = null;
  private started = false;
  private ended = false;
  private depth = 0;
  private inString = false;
  private escaped = false;
  private tail: Uint8Array[] = [];
  // (ignoreBOM: a U+FEFF stays in the text, where JSON.parse refuses it; without it the decoder drops one at the start of any group)
  private readonly text = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
  /** A separating comma has been read, and no element after it yet. */
  private afterComma = false;
  /** first: bytes already taken from the stream (after a head that the caller read). */
  private readonly reader: ReadableStreamDefaultReader<Uint8Array>;
  private first: Uint8Array | null;
  constructor(reader: ReadableStreamDefaultReader<Uint8Array>, first: Uint8Array | null = null) { this.reader = reader; this.first = first; }

  /** The next elements (possibly none), or null once the array is closed. */
  async next(): Promise<unknown[] | null> {
    if (this.ended) return null;
    for (;;) {
      let chunk: Uint8Array;
      if (this.first) { chunk = this.first; this.first = null; }
      else {
        const { done, value } = await this.reader.read();
        if (done) throw new Error("json rows: the text ends before its array does");
        chunk = value;
      }
      if (!chunk.length) continue;
      // (a few hundred KB at a time whatever the stream gives: one parse never holds more than that)
      if (chunk.length > RowReader.AT_ONCE) { this.first = chunk.subarray(RowReader.AT_ONCE); chunk = chunk.subarray(0, RowReader.AT_ONCE); }
      const rows = this.scan(chunk);
      if (rows) return rows;
    }
  }

  /** One chunk: the whole elements it completes (with what was carried over), or null when it completes none. */
  private scan(chunk: Uint8Array): unknown[] | null {
    let i = 0, from = 0, cut = -1, end = -1;
    if (!this.started) {
      while (i < chunk.length && (chunk[i] === 32 || chunk[i] === 10 || chunk[i] === 13 || chunk[i] === 9)) i++;
      if (i === chunk.length) return null;
      if (chunk[i] !== 91) throw new Error("json rows: not an array");
      this.started = true;
      from = ++i;
    }
    let depth = this.depth, inString = this.inString, escaped = this.escaped;
    for (; i < chunk.length; i++) {
      const c = chunk[i];
      if (inString) {
        if (escaped) escaped = false;
        else if (c === 92) escaped = true;
        else if (c === 34) inString = false;
      } else if (c === 34) inString = true;
      else if (c === 91 || c === 123) depth++;
      else if (c === 93 || c === 125) {
        if (depth === 0) {
          if (c !== 93) throw new Error("json rows: not an array");
          end = i;
          break;
        }
        depth--;
      } else if (c === 44 && depth === 0) cut = i;
    }
    this.depth = depth; this.inString = inString; this.escaped = escaped;
    const upTo = end >= 0 ? end : cut;
    if (upTo < 0) { // no element ends in this chunk
      this.carry = this.carry ? join(this.carry, chunk.subarray(from)) : chunk.slice(from);
      return null;
    }
    const part = chunk.subarray(from, upTo), bytes = this.carry ? join(this.carry, part) : part;
    if (end >= 0) {
      this.ended = true;
      this.carry = null;
      if (end + 1 < chunk.length) this.tail.push(chunk.slice(end + 1));
    } else this.carry = chunk.slice(upTo + 1);
    const rows = JSON.parse(`[${this.text.decode(bytes)}]`) as unknown[];
    // A comma separates two elements and nothing else: none before the first, none after the last, never two in a row. Inside a
    // group JSON.parse sees to it; here, at its two ends, wherever the chunks were cut: a group that a comma ends holds an element,
    // and so does the last group when a comma came before it.
    if (!rows.length && (end < 0 || this.afterComma)) throw new Error("json rows: a comma without an element");
    this.afterComma = end < 0;
    return rows;
  }

  /** Lets go of the stream (a read given up half way). */
  cancel(): Promise<void> { return this.reader.cancel().then(() => undefined, () => undefined); }

  /** What follows the array, to the end of the stream (at most `max` bytes: more THROWS). */
  async rest(max = 64): Promise<string> {
    if (!this.ended) throw new Error("json rows: the array is not closed");
    if (this.first) { this.tail.push(this.first); this.first = null; } // (what a long chunk held after the part that closed the array)
    let n = this.tail.reduce((a, b) => a + b.length, 0);
    for (;;) {
      if (n > max) throw new Error("json rows: text after the array");
      const { done, value } = await this.reader.read();
      if (done) break;
      this.tail.push(value);
      n += value.length;
    }
    return this.text.decode(this.tail.length === 1 ? this.tail[0] : this.tail.reduce((a, b) => join(a, b), new Uint8Array(0)));
  }
}

const join = (a: Uint8Array, b: Uint8Array) => {
  const out = new Uint8Array(a.length + b.length);
  out.set(a, 0);
  out.set(b, a.length);
  return out;
};

/** How a stored copy begins (lib/db.ts refresh, lib/edgecache.ts computeAndStore: JSON.stringify({ at, value })). */
const COPY_HEAD = /^\{"at":(\d{1,16}),"value":/;
/** A stored copy of a list, opened: its date and a reader of its rows; null when it does not begin as a copy does. The copy must
 * end with the one brace that closes it: check `await rows.rest() === "}"` after the last row. */
export async function openCopy(body: ReadableStream<Uint8Array>): Promise<{ at: number; rows: RowReader; cancel: () => Promise<void> } | null> {
  const reader = body.getReader();
  let head: Uint8Array = new Uint8Array(0);
  while (head.length < 64) {
    const { done, value } = await reader.read();
    if (done) break;
    head = head.length ? join(head, value) : value;
  }
  // (the head is ASCII when it is one)
  let start = "";
  for (let i = 0; i < Math.min(head.length, 40); i++) start += String.fromCharCode(head[i]);
  const m = COPY_HEAD.exec(start);
  if (!m) { await reader.cancel().catch(() => undefined); return null; }
  const rows = new RowReader(reader, head.subarray(m[0].length));
  return { at: Number(m[1]), rows, cancel: () => rows.cancel() };
}
