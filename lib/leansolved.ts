/**
 * (LEAN_SOLVED "1") The merged solved list's copy (lib/db.ts SOLVED_KEY: /api/solved, the boards' badges, the date the MCP tools give
 * as accepted_proofs_as_of), made without ever holding the ledger, the lists or the credits whole, as lib/leanstats.ts makes the
 * statistics. 1 Jan 2027: the minute job's merges (lib/db.ts renewMerges) still ran out of the Worker's memory, and this copy, which
 * only they made, was hours old.
 *
 * The same text as renewMerges' list step, byte for byte (tests/lean-solved.test.mjs compares them): lib/ledgercore.ts mergeSolved,
 * that is every row of the database's list with the points held in escrow shown as 0, then the ledger's first solves the database
 * lacks, newest first when there are any.
 *  - the database's lists are read as streams (lib/leanstats.ts leanList), the ledger a few shards at a time, folded on compact
 *    state with who solved, the points and the escrow (lib/leanworld.ts, `credits`);
 *  - each row is turned into its JSON at once and kept as bytes outside the JavaScript heap; the copy's text is put together from
 *    them in one block, never as a list of objects nor as a string.
 * Its date is the oldest of: the moment it began, the date of each stored list it read. Never the moment it is stored.
 * Nothing is published unless every read was whole (as lib/leanstats.ts), nor when the list made has FEWER rows than the copy
 * stored: the last copy stays, and the merges make the list as before when they get that far. An input of a form this was not
 * written for (lib/leanworld.ts Unfit) is left to them too.
 */
import { getProblem } from "@/lib/catalog";
import { openCopy } from "@/lib/jsonrows";
import { copyDate, leanList, LIST_REUSE_S, type LeanStore, type StatsFold } from "@/lib/leanstats";
import { LeanWorld, Unfit } from "@/lib/leanworld";
import { ESCROW_FROM, ledgerInParts, LEDGER_SHARD, physics, prKey } from "@/lib/ledger";
import { charsIn, nearHashAt, partHead, partSizes, PART_ROWS, routeOf } from "@/lib/listparts";
import { REPO } from "@/lib/site";
import { compactSolved, expandSolvedRow, longPr, type SolvedRow } from "@/lib/solvedrows";

/** (LEAN_ALONE, lib/db.ts) The list's step when no full merges follow it. reuse: how old a stored copy of a list may be and still be
 * read in place of the database (seconds). every: the least time between two attempts, and between two reads of the database
 * (seconds). Answered in it: tried, once the mark is stored and the lists are about to be read; fold, what the statistics take from
 * this same fold (lib/leanstats.ts statsFromFold), once the list made has passed its checks, whatever becomes of its writes.
 * lite, when given: the small copy of lib/livecopy.ts is wanted from this fold too. kind is asked what each row's problem is as
 * the rows pass (a number under 256: the ids are not kept), and rows is given, at the same moment as fold, every row of the list
 * made, in the list's order, as that copy's reader finds it in the stored list, with the list's date. */
export type Together = { reuse: number; every: number; tried?: boolean; fold?: StatsFold; lite?: { kind(id: string): number; rows(list: Iterable<LiteRow>, at: number): void } };
export type LiteRow = { kind: number; handle: string; model: string | null; created_at: string };
/** What `lite` keeps of each row while the list is made, 9 bytes a row: who, which model (each distinct text once), what the
 * problem is. The rows' dates are the ones the fold keeps for their order. */
class LiteRows {
  private who = new Int32Array(8192);
  private model = new Int32Array(8192);
  private kind = new Uint8Array(8192);
  private readonly texts: unknown[] = [];
  private readonly seen = new Map<unknown, number>();
  private rows = 0;
  private numberOf(v: unknown): number {
    let n = this.seen.get(v);
    if (n === undefined) { this.seen.set(v, n = this.texts.length); this.texts.push(v); }
    return n;
  }
  /** handle, model: as the row's JSON carries them (nothing for null). */
  add(kind: number, handle: unknown, model: unknown): void {
    const i = this.rows++;
    if (i === this.who.length) for (const k of ["who", "model"] as const) { const a = new Int32Array(i * 2); a.set(this[k]); this[k] = a; }
    if (i === this.kind.length) { const a = new Uint8Array(i * 2); a.set(this.kind); this.kind = a; }
    this.who[i] = this.numberOf(handle ?? null); this.model[i] = this.numberOf(model ?? null); this.kind[i] = kind;
  }
  *list(order: Int32Array | null, dates: string[]): Generator<LiteRow> {
    for (let j = 0; j < this.rows; j++) {
      const i = order ? order[j] : j;
      yield { kind: this.kind[i], handle: this.texts[this.who[i]] as string, model: this.texts[this.model[i]] as string | null, created_at: dates[i] };
    }
  }
}
export type SolvedDeps = {
  together?: Together;
  store: LeanStore;
  /** The database's answer to one read, its body not read yet. */
  answer: (fn: string) => Promise<Response>;
  /** The date of the stored copy of the merged list (0: none). */
  copyAt: () => Promise<number>;
  /** The key of that copy in the store. */
  copyKey: string;
  /** The mark of the last attempt: when it began (0: none; null: it cannot be read), and storing it (false: it could not be). */
  tried: { at(): Promise<number | null>; mark(at: number): Promise<boolean> };
  /** (LIST_PARTS) How many rows the stored list has by the index of its parts, when they are its newest copy; null: the index
   * cannot be read; undefined: they are not (the one copy is counted, as without them). */
  partsRows?: () => Promise<number | null | undefined>;
  /** (LIST_PARTS) Stores the list in parts, before its one text is made. Answers null once they are stored, else why they were
   * not, as a word for the log: nothing is published then. */
  parts?: (list: ListSplit, at: number) => Promise<string | null>;
  /** (LIST_PARTS) The longest one text that is stored (characters): a longer one is not even made, the parts are the copy. */
  oneMax?: number;
  /** (LIST_PARTS) Rows a part, when not lib/listparts.ts PART_ROWS. */
  partRows?: number;
};
/** A list cut in parts (lib/listparts.ts): each part's rows and bytes, first part first, and make(i), that part's text as UTF-8 with
 * its length in characters and its `near`. The rows are read, not taken: the one text can still be made after every part. */
export type ListSplit = { rows: number; sizes: { rows: number; bytes: number }[]; make(i: number): { body: Uint8Array; chars: number; near: string } };
/** A list that has no stored copy within its time is read from the database (the two are 40 MB) only once the stored merged list
 * is this old by its date (seconds). */
export const SOLVED_DB_EVERY_S = 600;
/** The least time between two attempts, made or not (the mark is stored before anything large is read). */
export const SOLVED_TRY_EVERY_S = 300;
/** made: the copy's text as UTF-8 (exactly JSON.stringify({ at, value: rows })), that text's length, and its date. kept: nothing to
 * publish, with a word for the log. */
export type SolvedAnswer = { made: { body: Uint8Array; chars: number; at: number; partsOnly?: true }; rows: Record<string, number> } | { kept: string };

/** The rows of a list, each as the bytes of its JSON, in blocks outside the JavaScript heap; found again by their number. */
export class RowBytes {
  private static readonly BLOCK = 1 << 20;
  private readonly blocks: (Uint8Array | null)[] = [];
  private readonly left: number[] = []; // block -> its rows not copied out yet
  private used = 0;                     // of the last block
  private block = new Int32Array(8192);
  private from = new Int32Array(8192);
  private size = new Int32Array(8192);
  private readonly utf8 = new TextEncoder();
  rows = 0;
  bytes = 0;
  chars = 0;
  add(text: string): void {
    const need = text.length * 3; // (UTF-8 takes at most three bytes for one unit of the text)
    let last = this.blocks.length ? this.blocks[this.blocks.length - 1] : null;
    if (!last || last.length - this.used < need) {
      this.blocks.push(last = new Uint8Array(Math.max(RowBytes.BLOCK, need)));
      this.left.push(0);
      this.used = 0;
    }
    const { read, written } = this.utf8.encodeInto(text, last.subarray(this.used));
    if (read !== text.length) throw new Error("lean solved: a row was not written whole");
    const i = this.rows++;
    if (i === this.block.length) for (const k of ["block", "from", "size"] as const) { const a = new Int32Array(i * 2); a.set(this[k]); this[k] = a; }
    this.block[i] = this.blocks.length - 1; this.from[i] = this.used; this.size[i] = written;
    this.left[this.blocks.length - 1]++;
    this.used += written; this.bytes += written; this.chars += text.length;
  }
  /** Copies row i into `out` at `to`, once; answers its size. A block whose rows are all copied is let go. */
  copy(i: number, out: Uint8Array, to: number): number {
    const b = this.block[i], block = this.blocks[b];
    if (!block) throw new Error("lean solved: a row copied twice");
    out.set(block.subarray(this.from[i], this.from[i] + this.size[i]), to);
    if (--this.left[b] === 0) this.blocks[b] = null;
    return this.size[i];
  }
  /** (LIST_PARTS) The size of row i in bytes, and row i copied into `out` at `to` without being taken (copy() still gives it once). */
  bytesOf(i: number): number { return this.size[i]; }
  read(i: number, out: Uint8Array, to: number): number {
    const block = this.blocks[this.block[i]];
    if (!block) throw new Error("lean solved: a row read after it was copied");
    out.set(block.subarray(this.from[i], this.from[i] + this.size[i]), to);
    return this.size[i];
  }
}

/** One row of the database's list as the merged list shows it (lib/solvedrows.ts expandSolvedRow, lib/ledgercore.ts escrowSolved,
 * compactSolved), and its date. Marks it in the fold. THROWS Unfit for a row of another form. */
export function rowOf(world: LeanWorld, r: unknown): { text: string; at: string } {
  // [problem_id, handle, agent, model, polarity, pr, points, created_at, contributors?]
  if (!Array.isArray(r) || r.length < 8 || r.length > 9 || typeof r[0] !== "string" || typeof r[5] !== "string") throw new Unfit("solved_row");
  if ((r[1] !== null && typeof r[1] !== "string") || typeof r[6] !== "number" || typeof r[7] !== "string") throw new Unfit("solved_row");
  world.markSolved(r[0], prKey(longPr(r[5])));
  const s = expandSolvedRow(r as SolvedRow);
  if (s.points > 0 && world.heldRow(s.problem_id, s.handle ?? "", s.polarity === "disproof", s.created_at)) s.points = 0;
  return { text: JSON.stringify(compactSolved(s)), at: s.created_at };
}

/** In which order mergeSolved gives the rows: the database's `db` rows as they came when nothing was added (null); else all of them
 * newest first by their date as text, rows of the same date in the order they had (its sort is stable). */
export function mergedOrder(dates: string[], db: number): Int32Array | null {
  if (dates.length === db) return null;
  const order = new Int32Array(dates.length);
  for (let i = 0; i < order.length; i++) order[i] = i;
  return order.sort((a, b) => (dates[a] < dates[b] ? 1 : dates[a] > dates[b] ? -1 : a - b));
}

/** The copy's text, as lib/edgecache.ts computeAndStore writes it: JSON.stringify({ at, value: rows }), in UTF-8. */
export function listBody(rows: RowBytes, order: Int32Array | null, at: number): { body: Uint8Array; chars: number } {
  const head = `{"at":${at},"value":[`, n = rows.rows, commas = Math.max(0, n - 1);
  const body = new Uint8Array(head.length + rows.bytes + commas + 2), chars = head.length + rows.chars + commas + 2;
  let to = 0;
  for (; to < head.length; to++) body[to] = head.charCodeAt(to);
  for (let i = 0; i < n; i++) {
    if (i) body[to++] = 44;
    to += rows.copy(order ? order[i] : i, body, to);
  }
  body[to++] = 93; body[to++] = 125;
  if (to !== body.length) throw new Error("lean solved: the text is not of the length counted");
  return { body, chars };
}

/** (LIST_PARTS) The same rows in the same order, cut in parts of `per` rows counted from the list's end (lib/listparts.ts): each
 * part is `{"at":at,"value":[…]}` with exactly the bytes its rows have in the one text. */
export function listSplit(rows: RowBytes, order: Int32Array | null, at: number, per = PART_ROWS): ListSplit {
  const head = partHead(at), from: number[] = [], sizes: { rows: number; bytes: number }[] = [];
  let n = 0;
  for (const count of partSizes(rows.rows, per)) {
    let bytes = head.length + (count - 1) + 2;
    for (let i = n; i < n + count; i++) bytes += rows.bytesOf(order ? order[i] : i);
    from.push(n);
    sizes.push({ rows: count, bytes });
    n += count;
  }
  return {
    rows: rows.rows, sizes,
    make(p) {
      const body = new Uint8Array(sizes[p].bytes), hashes = new Uint32Array(sizes[p].rows);
      let to = 0;
      for (; to < head.length; to++) body[to] = head.charCodeAt(to);
      for (let j = 0; j < sizes[p].rows; j++) {
        if (j) body[to++] = 44;
        const size = rows.read(order ? order[from[p] + j] : from[p] + j, body, to);
        hashes[j] = nearHashAt(body, to + 2); // (a row begins with [" and its id)
        to += size;
      }
      body[to++] = 93; body[to++] = 125;
      if (to !== body.length) throw new Error("lean solved: a part is not of the length counted");
      return { body, chars: charsIn(body), near: routeOf(hashes) };
    },
  };
}

/** How many rows the stored copy holds (0: there is none); null when it cannot be read to its end. Read a few thousand rows at a time. */
async function storedRows(d: SolvedDeps): Promise<number | null> {
  if (d.partsRows) {
    const byIndex = await d.partsRows();
    if (byIndex !== undefined) return byIndex;
  }
  let stored: ReadableStream<Uint8Array> | null;
  try { stored = await d.store.get(d.copyKey, { type: "stream", cacheTtl: 30 }); } catch { return null; }
  if (!stored) return 0;
  const copy = await openCopy(stored);
  if (!copy) return null;
  try {
    let n = 0;
    for (let part = await copy.rows.next(); part; part = await copy.rows.next()) n += part.length;
    return await copy.rows.rest() === "}" ? n : null;
  } catch {
    await copy.cancel();
    return null;
  }
}

/** What renewMerges' list step would publish, or why nothing is to be published. THROWS Unfit (lib/leanworld.ts) for an input the
 * lean way does not handle, and whatever a failed read throws: the caller publishes nothing then. */
export async function leanSolved(d: SolvedDeps, copies = true): Promise<SolvedAnswer> {
  const lists: Record<string, number> = {};
  const began = Date.now();
  /** The own date of every stored copy used as an input. */
  const dates: number[] = [];
  const t = d.together, reuse = t?.reuse ?? LIST_REUSE_S;
  // Said before anything large is read: what would be made now could not be dated later than the stored copy (the lists' stored
  // copies are no newer than it), or a list would have to be asked of the database too soon after the last time.
  if (copies) {
    const [a, b] = await Promise.all([copyDate(d, "steps_compact", reuse), copyDate(d, "solved_compact", reuse)]);
    const stored = await d.copyAt();
    if (Math.min(began, a ?? began, b ?? began) <= stored) return { kept: "newer_copy" };
    if ((a === null || b === null) && began - stored < (t?.every ?? SOLVED_DB_EVERY_S) * 1000) return { kept: "lists_wait" };
    // One attempt every five minutes at most, whatever becomes of it: an attempt that ends without a word (out of memory, out of
    // time) leaves only this mark, and the lists are not read again every minute. Without the mark, nothing is read.
    const tried = await d.tried.at();
    if (tried === null) return { kept: "no_mark" };
    if (began - tried < (t?.every ?? SOLVED_TRY_EVERY_S) * 1000) return { kept: "tried_lately" };
    if (!await d.tried.mark(began)) return { kept: "no_mark" };
  }
  if (t) t.tried = true;
  // The stored copy's rows are counted first, while nothing else is held.
  const have = await storedRows(d);
  if (have === null) return { kept: "stored_unread" };
  lists.stored = have;
  const made = await (async () => {
    // (in a function of its own: the fold's state is let go before the text is put together)
    const world = new LeanWorld(getProblem, LEDGER_SHARD, undefined, true, ESCROW_FROM);
    const steps = await leanList(d, "steps_compact", reuse, (rows) => world.addStepRows(rows), copies);
    lists.steps = steps.rows;
    if (steps.at !== undefined) dates.push(steps.at);
    if (!steps.rows) return "no_steps";
    for await (const list of ledgerInParts(true)) world.addEntries(list);
    lists.entries = world.entries;
    if (!world.entries) return "no_ledger";
    // (LEAN_ALONE: with the people of the credits that are not in the ledger, as lib/leanstats.ts folds: they count in the statistics'
    // number of contributors, and in nothing of the list)
    world.fold(t ? physics().map((c) => c.handle) : []);
    const text = new RowBytes(), at: string[] = [], lite = t?.lite ? new LiteRows() : null;
    const solved = await leanList(d, "solved_compact", reuse, (rows) => {
      for (const r of rows) {
        const x = rowOf(world, r);
        text.add(x.text); at.push(x.at);
        if (lite) { const row = r as SolvedRow; lite.add(t!.lite!.kind(row[0]), row[1], row[3]); }
      }
    }, copies);
    lists.solved = solved.rows;
    if (solved.at !== undefined) dates.push(solved.at);
    if (!solved.rows) return "no_solved";
    for (const s of world.extraRows(REPO)) {
      text.add(JSON.stringify(compactSolved(s))); at.push(s.created_at);
      if (lite) lite.add(t!.lite!.kind(s.problem_id), s.handle, s.model);
    }
    lists.extras = text.rows - solved.rows;
    // (LEAN_ALONE) What lib/leanstats.ts takes from its own fold, from this one: the same rows were marked (rowOf), in the same order.
    return { text, order: mergedOrder(at, solved.rows), fold: t ? { add: world.extras(), handles: world.handles } : null, lite: lite ? { rows: lite, dates: at } : null };
  })();
  if (typeof made === "string") return { kept: made };
  // Never a list with fewer rows than the one stored: a solution of record is not taken back by a renewal.
  if (made.text.rows < have) return { kept: "fewer_rows" };
  // Dated no later than any of its inputs: the moment this began, before the first read; the own date of each stored list used.
  const at = Math.min(began, ...dates);
  if (t && made.fold) t.fold = { ...made.fold, at, lists: { steps: lists.steps, entries: lists.entries, solved: lists.solved } };
  // (counted now and let go: only the small copy itself is held while the parts and the text are made)
  if (t?.lite && made.lite) t.lite.rows({ [Symbol.iterator]: () => made.lite!.rows.list(made.order, made.lite!.dates) }, at);
  made.lite = null;
  if (d.parts) {
    // (LIST_PARTS) The parts first, one at a time, while the rows are still held once; then the one text as before, while it is short
    // enough to be stored: the readers without the switch, and the day the switch is turned off, find it as they do today.
    const why = await d.parts(listSplit(made.text, made.order, at, d.partRows), at);
    if (why) return { kept: why };
    const chars = `{"at":${at},"value":[`.length + made.text.chars + Math.max(0, made.text.rows - 1) + 2;
    if (chars > (d.oneMax ?? Infinity)) return { made: { body: new Uint8Array(0), chars, at, partsOnly: true }, rows: lists };
  }
  return { made: { ...listBody(made.text, made.order, at), at }, rows: lists };
}
