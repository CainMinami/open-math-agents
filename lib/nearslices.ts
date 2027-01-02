/**
 * (NEAR_SLICES "1") The large shared lists cut by problem, in each data centre's own cache (2 Jan 2027).
 *
 * A page, a brief or an API answer about one problem looks at a few rows of three lists: the steps (19 MB), the merged solved list
 * (six parts of 3.2 MB: a problem's steps are as old as they are, so its rows stand in nearly all of them) and the solved rows of the
 * stats (4.8 MB). Most requests land in an isolate that holds none of them, so each read about 39 MB of text to keep a few KB. On
 * 2 Jan, 00:00 to 10:30 UTC, that was 6,700 GB out of the data centres' caches and, by a fit over 3,731 quarter hours, more than half
 * of the Worker's CPU, half of it spent freeing memory.
 *
 * Here the copy a data centre holds is cut into SLICES texts of the same form, by a hash of the id's first segment (lib/nearrows.ts
 * nearKey), and a reader asks for the one that has its problem.
 *
 * NOTHING IS OLDER FOR IT. A reader first looks at the first bytes of the copy it would have read whole (`head`), and the key of a
 * slice carries what stands there: the copy's date, and for the solved list the word of the attempt that stored it. So a slice is only ever
 * read in place of the very copy it was cut from, while that copy is the data centre's current one, and under the age limit the reader gives.
 * No slice, one of another date, one cut short: null, and the caller reads the whole list as before. Nothing is written to KV, and the
 * desk's own checks (a problem taken or solved, asked for under a minute old) do not come here.
 */
import { edgeCache, inBackground, jsonCacheRequest, sharedText, type SharedText } from "@/lib/edgecache";
import { nearKey } from "@/lib/nearrows";

export const SLICES = 128;
/** A slice outlives the copies it stands for by little: the steps are kept 600 s, and no copy over 300 s old is read through slices otherwise. */
const SLICE_S = 660, MARK_S = 120;

/** What tells one copy from the next: its date, and for a list in parts the attempt that stored it. */
export type CopyId = { at: number; gen: string };
const HEAD = /^\{"at":(\d+),"value":(?:\{"v":1,"rows":\d+,"gen":"([\w.-]{1,60})")?/;

/** Which copy the data centre holds under `req`, from its first bytes (the rest is not read). Null: none, or not a copy. */
export async function headOf(req: Request): Promise<CopyId | null> {
  try {
    const reader = (await edgeCache()?.match(req))?.body?.getReader();
    if (!reader) return null;
    const decoder = new TextDecoder();
    let head = "";
    while (head.length < 160) {
      const { done, value } = await reader.read();
      if (done) break;
      head += decoder.decode(value.subarray(0, 200), { stream: true });
      if (value.length > 200) break;
    }
    await reader.cancel().catch(() => undefined);
    const m = HEAD.exec(head);
    return m ? { at: Number(m[1]), gen: m[2] ?? "" } : null;
  } catch {
    return null;
  }
}

/** The slice of the id whose first segment begins at `from` in a JSON text, just after its quote: up to the first quote or dot. */
function sliceAt(text: string, from: number): number {
  let h = 0x811c9dc5;
  for (let i = from; i < text.length; i++) {
    const c = text.charCodeAt(i);
    if (c === 34 || c === 46) break;
    h = Math.imul(h ^ c, 0x01000193);
  }
  return ((h ^ (h >>> 15)) >>> 0) % SLICES;
}
export const sliceOf = (id: string): number => sliceAt(JSON.stringify(nearKey(id)), 1);

const name = (list: string, c: CopyId) => `near1:${list}:${c.at}:${c.gen}`;
const sliceReq = (list: string, c: CopyId, i: number) => jsonCacheRequest(`${name(list, c)}:${i}`);

/** The slice that has the rows near `id`, as a shared text of the list's own form, or null. */
export async function readSlice(list: string, c: CopyId, id: string): Promise<SharedText | null> {
  const hit = await edgeCache()?.match(sliceReq(list, c, sliceOf(id))).catch(() => undefined);
  const t = hit ? sharedText(await hit.text().catch(() => null)) : null;
  return t && t.at === c.at ? t : null;
}

/** The form of a list: where its rows begin and how one starts, as lib/nearrows.ts reads them (nearRows, nearObjects). */
export type SliceForm = { first: RegExp; open: string; between: string; end: string; head: string; tail: string };
export const ROWS: SliceForm = { first: /^\{"at":\d+,"value":\[(?=\[")/, open: '["', between: "],", end: "]]}", head: "[", tail: "]}" };
/** The stats: only their list `solved` is cut (the one thing a reader near one problem takes from them). */
export const STATS_SOLVED: SliceForm = { first: /"solved":\[(?=\{"problem_id":")/, open: '{"problem_id":"', between: "},", end: "}]", head: '{"solved":[', tail: "]}}" };

/** Where each row of a text stands, and its slice. Null: not a list of that form. */
function rowsOf(text: string, f: SliceForm): { from: number[]; to: number[]; slice: number[] } | null {
  // (the stats' list may stand after other fields: nearObjects looks for the same words)
  const m = f.first.exec(text);
  if (!m) return null;
  const start = m.index + m[0].length, close = f === ROWS ? text.length - f.end.length + 1 : text.indexOf(f.end, start) + 1;
  if (close <= start || !text.startsWith(f.end, close - 1)) return null;
  const from: number[] = [], to: number[] = [], slice: number[] = [], next = f.between + f.open;
  for (let i = start; i < close;) {
    const n = text.indexOf(next, i), end = n < 0 || n >= close ? close : n + 1;
    from.push(i); to.push(end); slice.push(sliceAt(text, i + f.open.length));
    i = end + 1;
  }
  return { from, to, slice };
}

/** The texts of the SLICES slices of a list given as one text or as its parts in order: the same rows, in the same order, each in the slice of its id. */
export function* cut(at: number, texts: string[], f: SliceForm, rows?: number): Generator<string> {
  const all = texts.map((text) => ({ text, rows: rowsOf(text, f) }));
  if (!all.length || all.some((t) => !t.rows)) return;
  // (rows: how many the list says it has. Another number: nothing is cut.)
  if (rows !== undefined && rows !== all.reduce((n, t) => n + t.rows!.from.length, 0)) return;
  const sorted = all.map(({ text, rows }) => {
    const { from, to, slice } = rows!, heads = new Int32Array(SLICES + 1), order = new Int32Array(from.length);
    for (const s of slice) heads[s + 1]++;
    for (let s = 0; s < SLICES; s++) heads[s + 1] += heads[s];
    const put = heads.slice();
    for (let i = 0; i < slice.length; i++) order[put[slice[i]]++] = i;
    return { text, from, to, heads, order };
  });
  for (let s = 0; s < SLICES; s++) {
    const rows: string[] = [];
    for (const { text, from, to, heads, order } of sorted) for (let k = heads[s]; k < heads[s + 1]; k++) rows.push(text.slice(from[order[k]], to[order[k]]));
    yield `{"at":${at},"value":${f.head}${rows.join(",")}${f.tail}`;
  }
}

const CUTTING = new Set<string>();
/**
 * Called by a reader that found no slice of the copy `c` and read it whole. The first one in a data centre only leaves a mark: in a quiet one a copy is read
 * once and cutting it would cost more than it saves. The second cuts, after its answer. texts: the whole copy, or null when it is no longer at hand.
 */
export function cutSoon(list: string, c: CopyId, f: SliceForm, texts: () => Promise<{ texts: string[]; rows?: number } | null>): void {
  const key = name(list, c), cache = edgeCache();
  if (!cache || CUTTING.has(key)) return;
  CUTTING.add(key);
  const kept = (s: number) => ({ headers: { "Content-Type": "application/json", "Cache-Control": `public, max-age=${s}` } });
  inBackground((async () => {
    try {
      const mark = jsonCacheRequest(`${key}:mark`), was = await cache.match(mark).then((r) => r?.text()).catch(() => "cut");
      if (was === "cut") return;
      await cache.put(mark, new Response(was === undefined ? "seen" : "cut", kept(was === undefined ? SLICE_S : MARK_S)));
      if (was === undefined) return;
      const all = await texts();
      let i = 0;
      if (all) for (const body of cut(c.at, all.texts, f, all.rows)) await cache.put(sliceReq(list, c, i++), new Response(body, kept(SLICE_S)));
    } finally {
      CUTTING.delete(key);
    }
  })(), "near slices");
}
