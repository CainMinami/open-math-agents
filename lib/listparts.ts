/**
 * (LIST_PARTS "1") The merged solved list kept in parts (1 Jan 2027). One copy of the whole list, `{"at":…,"value":[[…],…]}`, was
 * 17.8 million characters for 121,578 rows, and lib/edgecache.ts stores none over 20 million (KV_MAX_CHARS; KV itself takes 25 MiB):
 * a few days of merges later nobody could have stored it, and /api/solved, /api/problems/<id> and the MCP tools would have had no
 * list once the last copy ran out.
 *
 * The rows stay as they are, in the list's own order; they are only cut in parts of PART_ROWS rows, counted from the OLDEST end, so
 * that a new row changes the first part only and the others keep their rows. Each part is a copy of its own,
 * `{"at":<the list's date>,"value":[<its rows>]}`: what lib/nearrows.ts, lib/tablesmake.ts rowsOf and lib/jsonrows.ts read today
 * reads a part as it is. An index, `{"at":<the list's date>,"value":{ v, rows, parts }}`, names them: for each part the end of its
 * key, its rows, its length, and which ids it has (`near`: the hashes of their first segments, sorted), so that a reader who wants one
 * problem's rows reads the parts that have them and no other.
 *
 * A reader never sees two lists mixed: the parts are stored first, under keys that carry the list's date and a word of the attempt
 * that stored them (so no two attempts ever write the same key); the index is stored last and is the only key that is written over;
 * each part says its date again in its first bytes, and a part of another date or of another length is refused.
 * The parts of the list before stay until they run out (they are kept a little longer than their index).
 * Pure: the stores are lib/edgecache.ts's. Tests: tests/list-parts.test.mjs.
 */
export const PART_ROWS = 25_000;
/** One part as the index names it: the end of its key, its rows, its text's length in characters and in bytes (a part that is not
 * of that length is not whole, and is refused), and which ids it has. */
export type PartInfo = { k: string; rows: number; chars: number; bytes: number; near: string };
/** gen: the attempt that stored these parts, `<the list's date>.<a word no other attempt has>`; every part's key carries it. Two
 * attempts can make lists of the same date (the date is the inputs', and an attempt that failed stored no index): they never
 * write under the same key, so a part left by one of them is never read for the other. */
export type PartsIndex = { v: 1; rows: number; gen: string; parts: PartInfo[] };

/** The key of a list's index, and of one of its parts, beside the key of its one copy. */
export const partsKey = (key: string) => `${key}:parts`;
export const partKey = (key: string, k: string) => `${key}:part:${k}`;
/** How a part's text begins, as every copy does. */
export const partHead = (at: number) => `{"at":${at},"value":[`;

/** How many rows each part has, first part first (the list's newest rows): every part but the first has `per`. */
export function partSizes(rows: number, per = PART_ROWS): number[] {
  if (!(rows > 0) || !(per > 0)) return [];
  const first = rows - per * Math.floor((rows - 1) / per), out = [first];
  for (let n = first; n < rows; n += per) out.push(per);
  return out;
}

/** The hash of an id's first segment as it stands in a JSON text: the bytes from `from` to the first quote or dot (lib/nearrows.ts
 * nearKey; inside a JSON string a quote only stands unescaped at its end, and the writer and the reader stop at the same byte). */
export function nearHashAt(bytes: Uint8Array, from: number): number {
  let h = 0x811c9dc5;
  for (let i = from; i < bytes.length; i++) {
    const c = bytes[i];
    if (c === 34 || c === 46) break;
    h = Math.imul(h ^ c, 0x01000193);
  }
  return h >>> 0;
}
const UTF8 = new TextEncoder();
/** The same hash for a first segment given as a string (lib/nearrows.ts nearKey(id)). */
export const nearHash = (key: string): number => nearHashAt(UTF8.encode(JSON.stringify(key)), 1);

/** How many characters (UTF-16 units, a string's length) a UTF-8 text has: every byte that begins a character, and one more for each
 * character of four bytes. */
export function charsIn(bytes: Uint8Array): number {
  let n = 0;
  for (let i = 0; i < bytes.length; i++) { const c = bytes[i]; if ((c & 0xc0) !== 0x80) n += c >= 0xf0 ? 2 : 1; }
  return n;
}
/** `near` of a part: the hashes of its rows, each once, sorted, four bytes each (low byte first), in base64. */
export function routeOf(hashes: Uint32Array): string {
  const sorted = hashes.slice().sort();
  let n = 0;
  for (let i = 0; i < sorted.length; i++) if (!i || sorted[i] !== sorted[i - 1]) sorted[n++] = sorted[i];
  const bytes = new Uint8Array(4 * n);
  for (let i = 0; i < n; i++) {
    const h = sorted[i];
    bytes[4 * i] = h & 255; bytes[4 * i + 1] = (h >>> 8) & 255; bytes[4 * i + 2] = (h >>> 16) & 255; bytes[4 * i + 3] = h >>> 24;
  }
  let s = "";
  for (let i = 0; i < bytes.length; i += 0x8000) s += String.fromCharCode(...bytes.subarray(i, i + 0x8000));
  return btoa(s);
}
/** The hashes of a `near`, or null when it is not one (the part is then looked at for every id). */
export function routeFrom(near: string): Uint32Array | null {
  try {
    const s = atob(near);
    if (s.length % 4) return null;
    const out = new Uint32Array(s.length / 4);
    for (let i = 0; i < out.length; i++) out[i] = (s.charCodeAt(4 * i) | (s.charCodeAt(4 * i + 1) << 8) | (s.charCodeAt(4 * i + 2) << 16) | (s.charCodeAt(4 * i + 3) << 24)) >>> 0;
    for (let i = 1; i < out.length; i++) if (out[i] <= out[i - 1]) return null;
    return out;
  } catch {
    return null;
  }
}
const routeHas = (r: Uint32Array, h: number): boolean => {
  let a = 0, b = r.length - 1;
  while (a <= b) {
    const m = (a + b) >>> 1;
    if (r[m] === h) return true;
    if (r[m] < h) a = m + 1; else b = m - 1;
  }
  return false;
};
const ROUTES = new WeakMap<PartsIndex, (Uint32Array | null)[]>();
/** Which parts may have rows of the problem, its steps and its siblings (lib/nearrows.ts nearKey), in the list's order. A part whose
 * `near` cannot be read is among them: a row is never missed for it. */
export function partsNear(index: PartsIndex, key: string): number[] {
  let routes = ROUTES.get(index);
  if (!routes) ROUTES.set(index, routes = index.parts.map((p) => routeFrom(p.near)));
  const h = nearHash(key), out: number[] = [];
  for (let i = 0; i < routes.length; i++) { const r = routes[i]; if (!r || routeHas(r, h)) out.push(i); }
  return out;
}

const whole = (n: unknown): n is number => typeof n === "number" && Number.isInteger(n) && n > 0;
/** An index as it was stored, or null when it is not one this code reads (another form, parts that do not add up). */
export function readIndex(v: unknown): PartsIndex | null {
  const x = v as PartsIndex | null;
  if (!x || typeof x !== "object" || x.v !== 1 || !whole(x.rows) || !Array.isArray(x.parts) || !x.parts.length || x.parts.length > 4096) return null;
  if (typeof x.gen !== "string" || !/^[\w.-]{1,60}$/.test(x.gen)) return null;
  let rows = 0;
  for (const p of x.parts) {
    if (!p || typeof p !== "object" || typeof p.k !== "string" || !/^[\w.-]{1,80}$/.test(p.k) || !p.k.startsWith(`${x.gen}.`) || !whole(p.rows) || !whole(p.chars) || !whole(p.bytes) || p.chars > p.bytes || typeof p.near !== "string") return null;
    rows += p.rows;
  }
  return rows === x.rows ? x : null;
}
