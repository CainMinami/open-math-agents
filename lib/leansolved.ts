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
 * stored: the last copy stays, and the merges make the list as before when they get that far. (LEAN_FEWER, `fewer` below: rows that
 * were really taken back leave the list once two reads, minutes apart, lack exactly the same few ids.) An input of a form this was not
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
/**
 * (LEDGER_GUARD) What a list was made from, kept with it: how many entries the ledger had in each of its shards (`per`, by the shard's
 * number; their sum is `entries`) and how many steps the database's list had. Neither falls in ordinary life: the site adds to the
 * ledger and never takes an entry out, a shard of an older thousand of pull requests only ever gains one, and a step stays once
 * registered. The list's only check was its number of rows, and a ledger that is read short gives about as many: with its oldest shard
 * missing, 5 proofs left the list while 11 other rows came out wrong, and the list was stored at once (2 Jan 2027). So, at each list,
 * the numbers are compared with those of the stored list, SHARD BY SHARD (the new entries of the newest shard do not make up for an old
 * one that is gone), and a list made from fewer entries in any shard, or from fewer steps, is not stored (`ledger_fell`; the statistics
 * and the small copy of the same fold are not made either):
 *  - at first sight, always: a meta or a shard that one read found missing or old is back at the next, and nothing reached the page
 *    (the caller looks again at its next run, not a turn later);
 *  - a fall of at most `small` entries in all and `small` steps that is still there, no larger, `apart` seconds later is taken for what
 *    the ledger and the database now hold (an entry or a few steps taken out by hand): the list is stored, with its own record;
 *  - a larger one is refused for as long as it lasts, and NO LONGER THAN `limit` seconds after it was first seen: while the list is
 *    over five minutes old the desk hands out a step only after its own last reads, and none past its limit (lib/desklate.ts), and
 *    a list must not stay old for hours because entries or steps were taken out on purpose. Then the guard gives way: the list is stored whatever is missing, with its record, and says so
 *    (`gave_way`, once the list passed its other checks): a real loss that lasts that long does reach the page, and that line is the
 *    only trace of it. (`held`: the guard gave way and the list has fewer rows than the stored one, which is refused as ever.)
 * No record of the stored list (the first list after the switch, a list another maker stored): nothing to compare with, the list is
 * stored as before, with its record. say(): one line for the log each time a fall is seen, or no record found.
 */
export type ListMade = { entries: number; steps: number; per?: number[] };
/** A fall seen and refused: under which stored list (its date), when it was first seen, and since when at its present size (how many
 * entries and steps are missing in all). */
export type ListFall = { of: number; first: number; at: number; size: number };
export type GuardDeps = {
  small: number; apart: number; limit: number;
  /** of(): the record of the list of that date; null: there is none, undefined: it cannot be read. keep(): false when not kept. */
  made: { of(at: number): Promise<ListMade | null | undefined>; keep(at: number, made: ListMade): Promise<boolean> };
  fall: { last(): Promise<ListFall | null | undefined>; keep(fall: ListFall): Promise<boolean> };
  /** missing: the entries that shards lost, whatever others gained; shards: how many lost some; since: seconds since the first sight. */
  say(outcome: "refused" | "accepted" | "gave_way" | "held" | "unguarded", why: string, was: ListMade | null, now: ListMade, more?: { missing: number; shards: number; since: number }): void;
};
/** What `now` has less than `was`: entries, shard by shard (by the totals for a record without shards), and steps. */
export function listFall(was: ListMade, now: ListMade): { missing: number; shards: number; steps: number } {
  let missing = 0, shards = 0;
  if (was.per && now.per) {
    for (let k = 0; k < was.per.length; k++) { const less = (was.per[k] ?? 0) - (now.per[k] ?? 0); if (less > 0) { missing += less; shards++; } }
  } else if (was.entries > now.entries) { missing = was.entries - now.entries; shards = 1; }
  return { missing, shards, steps: Math.max(0, was.steps - now.steps) };
}
/** Why the list made from `now` is not to be stored over the list of `storedAt`; null: nothing against it; gave(): the guard gave
 * way after its time limit, to be said once it is known whether the list is stored (GuardDeps). */
async function fallen(g: GuardDeps, storedAt: number, now: ListMade, began: number): Promise<string | { gave(stored: boolean): void } | null> {
  const was = storedAt ? await g.made.of(storedAt).catch(() => undefined) : null;
  if (was === undefined) return "guard_unread";
  if (!was) { if (storedAt) g.say("unguarded", "no_record", null, now); return null; }
  const less = listFall(was, now), size = less.missing + less.steps;
  if (!size) return null;
  const seen = await g.fall.last().catch(() => undefined);
  if (seen === undefined) return "guard_unread";
  const under = !!seen && seen.of === storedAt, first = under ? seen.first : began, more = { missing: less.missing, shards: less.shards, since: Math.round((began - first) / 1000) };
  // (the limit counts from the first sight under this stored list, whatever the fall became since)
  if (more.since >= g.limit) return { gave: (stored) => g.say(stored ? "gave_way" : "held", stored ? "time_limit" : "fewer_rows", was, now, more) };
  const small = less.missing <= g.small && less.steps <= g.small, grew = !under || size > seen.size;
  // (no larger than when it was seen: one that grows is seen anew)
  if (small && !grew && began - seen.at >= g.apart * 1000) { g.say("accepted", "lasted", was, now, more); return null; }
  if (grew && !await g.fall.keep({ of: storedAt, first, at: began, size })) return "guard_unread";
  g.say("refused", !small ? "too_large" : !under ? "first_sight" : grew ? "grew" : "too_soon", was, now, more);
  return "ledger_fell";
}
/**
 * (LEAN_FEWER) When a shorter list may be published after all. One read that lacks rows proves nothing (a page of an answer lost, a
 * copy of the database that is behind), and a proof that leaves the list by mistake is worse than a list that is old: so a shorter list
 * is stored only when ALL of this holds, and is refused as before otherwise.
 *  - both lists of this attempt came from the database itself, each answer whole (whole(): status 200, never a part of an answer);
 *  - the stored list has its record (`made`: ListOnly, kept with each list while this is on), and against it: no shard of the ledger
 *    has fewer entries now, the steps did not fall by more than the ids lacking, and NONE of the ids lacking is one that only the
 *    ledger gave. A ledger read short (a meta or a shard missing, twice in the same way) takes exactly such rows out, and the
 *    database's statistics never named them, so that the rules below held for them without meaning anything: two such reads
 *    agreed and real proofs left the list (found by the second reader, 2 Jan 2027). No record, no shorter list;
 *  - the stored list could be read, every part of it, is the list of that record, and has the rows its index says;
 *  - the database's answer has a proof at least as new as every row it lacks (an answer that is behind, a copy of the database that
 *    lags or a cache of it that stopped, lacks the newest rows: it has nothing newer than them);
 *  - the ids the stored list has and the list made lacks are at most `max`;
 *  - the database, asked in another way at this moment, counts none of them any more (counted(): every one of these ids was listed
 *    as solved by the statistics stored with the list, which the first of the two attempts shows, and the database's own
 *    statistics, read now at each attempt, name none of them). A page lost
 *    from the list's answer, or an answer the database cuts at a number of rows, still has its rows counted there; an id the
 *    statistics never list cannot leave the list this way;
 *  - the attempt before this one, at least `apart` and at most `within` seconds earlier, lacked EXACTLY the same ids (last(): what it
 *    kept; keep(): kept for the next one, or cleared once a list is let through).
 * say(): one line for the log each time, with how many ids are lacking and no id.
 */
export type FewerDeps = {
  max: number; apart: number; within: number;
  /** of(): the record of the list of that date; null: there is none, undefined: it cannot be read. keep(): false when not kept. */
  made: { of(at: number): Promise<ListOnly | null | undefined>; keep(at: number, made: ListOnly): Promise<boolean> };
  whole(): boolean;
  /** Every row of the stored list of that date, its id and its date, a part at a time; false when it is not that list or cannot be
   * read whole. */
  stored(of: number, each: (id: string, created_at: string) => void): Promise<boolean>;
  /** Of these ids: how many the stored statistics list as solved (`before`), how many the database's statistics name now (`now`).
   * null: one of the two could not be read whole. */
  counted(ids: string[]): Promise<{ before: number; now: number } | null>;
  /** undefined: it cannot be read. */
  last(): Promise<FewerSeen | null | undefined>;
  keep(seen: FewerSeen | null): Promise<boolean>;
  say(outcome: "accepted" | "refused", why: string, ids: number): void;
};
/** (LEAN_FEWER) What a list was made from, with a number (idNumber) for each id that only the ledger gave: kept with the list, under
 * its date, for the day a shorter list comes. Apart from the guard's record: it is larger (production-size data: 1,889 such ids,
 * 34 KB) and read only when a list came out shorter. */
export type ListOnly = ListMade & { only: number[] };
/** What an attempt that was refused for fewer rows saw: its list's date, and a number for each id it lacked (never the ids), sorted. */
export type FewerSeen = { at: number; ids: number[] };
/** A number under 2^53 for an id: two 32-bit hashes of its text. */
function idNumber(id: string): number {
  let a = 0x811c9dc5, b = 0x9747b28c;
  for (let i = 0; i < id.length; i++) { const c = id.charCodeAt(i); a = Math.imul(a ^ c, 0x01000193); b = Math.imul(b ^ c, 0x5bd1e995); b ^= b >>> 15; }
  return (a >>> 0) * 2097152 + (b >>> 11);
}
/**
 * (LEAN_FEWER) Which of `wanted` a JSON text has as strings: anywhere in it (`any`), and inside an array that is the value of a key
 * "solved" (`solved`; `listed`: how many strings that array has in all). whole: the text is one value, ended where it ends. Read a
 * piece at a time, none of it kept: a few kilobytes whatever its length (the database's statistics are 9 MB). A string with an escape,
 * or of more than 256 bytes, is none of `wanted`.
 */
export async function stringsIn(stream: ReadableStream<Uint8Array>, wanted: Iterable<string>): Promise<{ whole: boolean; any: Set<string>; solved: Set<string>; listed: number }> {
  const utf8 = new TextEncoder(), text = new TextDecoder(), hashOf = (b: Uint8Array, n: number) => { let h = 0x811c9dc5; for (let i = 0; i < n; i++) h = Math.imul(h ^ b[i], 0x01000193); return h >>> 0; };
  const want = new Set(wanted), hashes = new Set<number>();
  for (const w of want) { const b = utf8.encode(w); hashes.add(hashOf(b, b.length)); }
  const any = new Set<string>(), solved = new Set<string>(), buf = new Uint8Array(256);
  // quoted: inside a string (n: its bytes so far, -1 once it cannot be one of `wanted`); last: the string that just ended; key: the
  // key whose value comes next; within: the depth of the "solved" array we are in, or 0; ended: the first value is over.
  let quoted = false, escaped = false, n = 0, h = 0x811c9dc5, last: string | null = null, key: string | null = null, depth = 0, within = 0, listed = 0, ended = false, whole = true, began = false;
  const reader = stream.getReader();
  for (;;) {
    const { done, value } = await reader.read();
    if (done) break;
    for (let i = 0; i < value.length; i++) {
      const c = value[i];
      if (quoted) {
        if (escaped) { escaped = false; continue; }
        if (c === 92) { escaped = true; n = -1; continue; }
        if (c !== 34) { if (n >= 0 && n < 256) { buf[n++] = c; h = Math.imul(h ^ c, 0x01000193); } else n = -1; continue; }
        quoted = false;
        if (within) listed++;
        last = null;
        // (six bytes: the key "solved" itself)
        if (n >= 0 && (n === 6 || hashes.has(h >>> 0))) {
          const s = text.decode(buf.subarray(0, n));
          last = s;
          if (want.has(s)) { any.add(s); if (within) solved.add(s); }
        }
        if (!depth) ended = true;
        continue;
      }
      if (c === 32 || c === 10 || c === 13 || c === 9) continue;
      if (ended) { whole = false; continue; }
      began = true;
      if (c === 34) { quoted = true; n = 0; h = 0x811c9dc5; key = null; continue; }
      if (c === 58) { key = last; last = null; continue; }
      last = null;
      if (c === 91 || c === 123) { depth++; if (c === 91 && key === "solved" && !within) within = depth; key = null; continue; }
      if (c === 93 || c === 125) { if (within === depth) within = 0; if (--depth <= 0) ended = true; continue; }
      if (c !== 44) key = null;
      // (a number or a word that is the whole text ends with it)
    }
  }
  return { whole: whole && began && !quoted && depth === 0, any, solved, listed };
}
/** Whether the list made, shorter than the stored one, may be stored (FewerDeps). Reads the stored list once, a part at a time, and
 * holds 9 bytes for each row of the list made. */
async function fewerAgreed(f: FewerDeps, rows: RowBytes, fromDatabase: boolean, newest: number, at: number, have: number, of: number, now: ListMade): Promise<boolean> {
  if (!fromDatabase || !f.whole()) { f.say("refused", fromDatabase ? "partial_answer" : "from_a_copy", have - rows.rows); return false; }
  const was = of ? await f.made.of(of).catch(() => undefined) : null;
  if (!was || !Array.isArray(was.only)) { f.say("refused", "no_list_record", have - rows.rows); return false; }
  // (whatever the guard let through: a ledger with fewer entries is no ground for a shorter list)
  if (listFall(was, now).missing) { f.say("refused", "ledger_fell", have - rows.rows); return false; }
  const only = new Set(was.only);
  const made = new Float64Array(rows.rows), used = new Uint8Array(rows.rows);
  for (let i = 0; i < made.length; i++) made[i] = idNumber((JSON.parse(rows.textOf(i)) as SolvedRow)[0]);
  made.sort();
  const lacking: number[] = [], lackingIds: string[] = [];
  let count = 0, lack = 0, behind = false, ledgerOnly = 0;
  const read = await f.stored(of, (id, date) => {
    count++;
    // (an id the list has twice is looked for twice)
    const n = idNumber(id);
    let lo = 0, hi = made.length;
    while (lo < hi) { const mid = (lo + hi) >> 1; if (made[mid] < n) lo = mid + 1; else hi = mid; }
    while (lo < made.length && made[lo] === n && used[lo]) lo++;
    if (lo < made.length && made[lo] === n) used[lo] = 1;
    else {
      if (++lack <= f.max) { lacking.push(n); lackingIds.push(id); }
      if (only.has(n)) ledgerOnly++;
      if (!(Date.parse(date) <= newest)) behind = true;
    }
  }).catch(() => false);
  if (!read || count !== have) { f.say("refused", "stored_unread", have - rows.rows); return false; }
  if (ledgerOnly) { f.say("refused", "ledger_only", lack); return false; }
  if (was.steps - now.steps > lack) { f.say("refused", "ledger_fell", lack); return false; }
  if (behind) { f.say("refused", "behind", lack); return false; }
  if (lack > f.max) { f.say("refused", "over_the_cap", lack); return false; }
  const seen = await f.last().catch(() => undefined);
  if (seen === undefined) { f.say("refused", "no_record", lack); return false; }
  lacking.sort((x, y) => x - y);
  const age = seen ? at - seen.at : NaN, same = !!seen && seen.ids.length === lacking.length && seen.ids.every((n, i) => n === lacking[i]);
  // (an id that a JSON text would not hold as it is written cannot be looked for: none has one today)
  const second = lackingIds.some((id) => /["\\\u0000-\u001f]/.test(id)) ? null : await f.counted(lackingIds).catch(() => null);
  if (!second) { f.say("refused", "no_second_count", lack); return false; }
  // (that the stored statistics listed every one of them was shown by the attempt these ids are kept from, and is not asked again:
  // the job runs every minute, and between the two attempts the statistics are renewed on their own, without the ids taken back)
  if (!(same && age >= 0 && age <= f.within * 1000) && second.before < lackingIds.length) { f.say("refused", "not_in_statistics", lack); return false; }
  if (second.now > 0) { f.say("refused", "still_counted", lack); return false; }
  if (same && age >= f.apart * 1000 && age <= f.within * 1000) {
    // (cleared first: what let one list through lets no other)
    if (!await f.keep(null)) { f.say("refused", "no_record", lack); return false; }
    f.say("accepted", "same_twice", lack);
    return true;
  }
  // (too soon after the read it agrees with: that one is kept, for the next turn)
  if (same && age >= 0 && age < f.apart * 1000) { f.say("refused", "too_soon", lack); return false; }
  const kept = await f.keep({ at, ids: lacking });
  f.say("refused", !kept ? "no_record" : seen && age >= 0 && age <= f.within * 1000 ? "not_the_same" : "first_read", lack);
  return false;
}
export type SolvedDeps = {
  /** (LEAN_FEWER) Absent: a list with fewer rows than the stored one is never published, as before. */
  fewer?: FewerDeps;
  /** (LEDGER_GUARD) Absent: the ledger's entries and the steps are not compared with the stored list's, as before. */
  guard?: GuardDeps;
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
  /** (LEAN_FEWER) Row i as text, without being taken. */
  textOf(i: number): string {
    const block = this.blocks[this.block[i]];
    if (!block) throw new Error("lean solved: a row read after it was copied");
    return new TextDecoder().decode(block.subarray(this.from[i], this.from[i] + this.size[i]));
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
    // (LEDGER_GUARD, LEAN_FEWER: each list given is one shard's, both families together; its number is its pull requests' thousand)
    const per: number[] = [];
    for await (const list of ledgerInParts(true)) {
      world.addEntries(list);
      if ((d.guard || d.fewer) && list.length) { const k = Math.floor(list[0].pr / LEDGER_SHARD); per[k] = (per[k] ?? 0) + list.length; }
    }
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
    // (LEAN_FEWER: a number for each id that only the ledger gave, for this list's record)
    const only: number[] | undefined = d.fewer ? [] : undefined;
    for (const s of world.extraRows(REPO)) {
      text.add(JSON.stringify(compactSolved(s))); at.push(s.created_at);
      if (lite) lite.add(t!.lite!.kind(s.problem_id), s.handle, s.model);
      only?.push(idNumber(s.problem_id));
    }
    lists.extras = text.rows - solved.rows;
    // (LEAN_ALONE) What lib/leanstats.ts takes from its own fold, from this one: the same rows were marked (rowOf), in the same order.
    // (LEAN_FEWER, and only for a list that came out shorter) where the two lists came from, and the date of the newest row the
    // database's own answer has
    let newest = 0;
    if (d.fewer && text.rows < have) for (let i = 0; i < solved.rows; i++) newest = Math.max(newest, Date.parse(at[i]) || 0);
    return { text, order: mergedOrder(at, solved.rows), fold: t ? { add: world.extras(), handles: world.handles } : null, lite: lite ? { rows: lite, dates: at } : null,
      per: d.guard || d.fewer ? Array.from(per, (n) => n ?? 0) : undefined, only, fromDatabase: steps.from === "database" && solved.from === "database", newest };
  })();
  if (typeof made === "string") return { kept: made };
  // (LEDGER_GUARD) Nor a list made from fewer entries of the ledger, or fewer steps, than the stored one was.
  const from: ListMade = { entries: lists.entries, steps: lists.steps, per: made.per };
  const storedAt = have && (d.guard || (d.fewer && made.text.rows < have)) ? await d.copyAt() : 0;
  const fell = d.guard ? await fallen(d.guard, storedAt, from, began) : null;
  if (typeof fell === "string") return { kept: fell };
  // Dated no later than any of its inputs: the moment this began, before the first read; the own date of each stored list used.
  const at = Math.min(began, ...dates);
  // Never a list with fewer rows than the one stored: a solution of record is not taken back by a renewal. (LEAN_FEWER: unless two
  // reads agree on the few rows that are gone, and none of them is the ledger's, fewerAgreed.)
  if (made.text.rows < have && !(d.fewer && await fewerAgreed(d.fewer, made.text, made.fromDatabase, made.newest, at, have, storedAt, from))) { fell?.gave(false); return { kept: "fewer_rows" }; }
  // (LEAN_FEWER) Its record with each list, before it. One that is not kept stops nothing now: a shorter list after this one is refused.
  if (d.fewer && made.only) await d.fewer.made.keep(at, { ...from, only: made.only }).catch(() => false);
  // (LEDGER_GUARD) The record first: a list is never stored without the one the next list is compared with.
  if (d.guard && !await d.guard.made.keep(at, from).catch(() => false)) return { kept: "guard_unread" };
  fell?.gave(true);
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
