/**
 * (LEAN_STATS "1") The statistics' copy, the list of what is solved that the desk reads (lib/db.ts deskSolved; its age decides
 * whether steps are handed out, lib/deskclosed.ts), made without ever holding the ledger, the lists or the credits whole.
 * 31 Dec 2026: the minute job's merges (lib/db.ts renewMerges) hold the parsed lists of steps and of solutions, every ledger
 * entry and every credit at once, several times the Worker's 128 MB at today's sizes; most runs ended exceededMemory and
 * this copy was renewed every few hours.
 *
 * The same answer as renewMerges' statistics step, byte for byte (tests/lean-stats.test.mjs compares them):
 *  - the two large lists are read as streams, a few thousand rows at a time (lib/jsonrows.ts): from the network's copy that
 *    lib/db.ts api() keeps of each ("v1:<function>?{}") while it is within its time to live, else from the database;
 *  - the ledger is read a few shards at a time (lib/ledger.ts ledgerInParts) and folded on compact state (lib/leanworld.ts);
 *  - the statistics themselves (9 MB) are read and merged as before (lib/db.ts statsDb, lib/ledgercore.ts mergeStats).
 * Its date is the oldest of: the moment it began, the statistics' own date, the date of each stored list it read.
 * Nothing is published unless every read was whole: a list that is empty or cut, a shard that cannot be read, a ledger with
 * no entry, statistics without a solved list all leave the last copy as it is. An input of a form the fold was not
 * written for (lib/leanworld.ts Unfit) leaves the work to renewMerges, as before.
 */
import { getProblem } from "@/lib/catalog";
import { openCopy, RowReader } from "@/lib/jsonrows";
import { ledgerInParts, LEDGER_SHARD, mergeStats, physics, prKey } from "@/lib/ledger";
import { LeanWorld, Unfit, type LeanFirst } from "@/lib/leanworld";
import { longPr } from "@/lib/solvedrows";
import type { Stats } from "@/lib/db";
import type { World } from "@/lib/ledgercore";

export type LeanStore = { get(k: string, o: { type: "stream"; cacheTtl?: number }): Promise<ReadableStream<Uint8Array> | null> };
export type LeanDeps = {
  store: LeanStore;
  /** The database's answer to one read, its body not read yet. */
  answer: (fn: string) => Promise<Response>;
  /** The date of the stored statistics' copy (0: none). */
  copyAt: () => Promise<number>;
  /** The database's statistics as lib/db.ts statsDb gives them (a copy of them while it is within its time), and when the database
   * computed them. fresh: asked of the database now. */
  stats: (fresh: boolean) => Promise<{ value: Stats; at: number | undefined }>;
};
/** How old a stored copy of a list may be and still be read in place of the database (seconds; lib/db.ts api() keeps them as long). The
 * copy made from it is dated by it: lower, its date is newer and the database is read more often. */
export const LIST_REUSE_S = 600;
/** A list that has no such copy is read from the database (the two are 44 MB), and this step can run every minute: it does so only
 * once the stored statistics are this old by their date (seconds). */
export const LIST_DB_EVERY_S = 300;
/** made: the statistics and their date. kept: nothing to publish, with a word for the log. */
export type LeanAnswer = { made: { value: Stats; at: number }; rows: Record<string, number> } | { kept: string };
export { Unfit };
/** A stored copy of a list that is within its time and cannot be read to its end. */
export class CopyCut extends Error {
  constructor(fn: string) { super(`lean stats: the copy of ${fn} is cut`); this.name = "CopyCut"; }
}

/**
 * Every row of one of the database's lists, given to `each` a few thousand at a time; answers how many. As lib/db.ts api(fn, {}, ttl)
 * reads it: the network's copy while it is under ttl seconds old, else the database. The database's answer is read and NOT stored
 * here: storing it takes the whole text in one piece (25 MB for the steps, and as much again while it is sent), which is the memory
 * this step exists to do without; the next reader of the list stores it, as before (in the minute job: the merges, right after).
 * THROWS when the list cannot be read whole (CopyCut for a stored copy: the caller starts again without the copies).
 */
export async function leanList(d: Pick<LeanDeps, "store" | "answer">, fn: string, ttl: number, each: (rows: unknown[]) => void, copies = true): Promise<{ rows: number; from: "copy" | "database"; at?: number }> {
  let rows = 0;
  const stored = copies ? await d.store.get(`v1:${fn}?{}`, { type: "stream", cacheTtl: 30 }).catch(() => null) : null;
  const copy = stored ? await openCopy(stored) : null;
  if (copy) {
    const age = Date.now() - copy.at;
    if (age >= 0 && age < ttl * 1000) {
      // (a copy that is cut or damaged: the caller starts again from the database, as lib/db.ts api() reads past a copy it cannot parse)
      try {
        for (let part = await copy.rows.next(); part; part = await copy.rows.next()) { rows += part.length; each(part); }
        if (await copy.rows.rest() !== "}") throw new Error("cut");
      } catch (e) {
        await copy.cancel();
        if (e instanceof Unfit) throw e;
        throw new CopyCut(fn);
      }
      // (at: the copy's own date, which the caller's date may not pass)
      return { rows, from: "copy", at: copy.at };
    }
    await copy.cancel();
  }
  const answer = await d.answer(fn), body = answer?.body;
  if (!body) throw new Error(`lean stats: no answer for ${fn}`);
  const reader = new RowReader(body.getReader());
  try {
    for (let part = await reader.next(); part; part = await reader.next()) { rows += part.length; each(part); }
    if ((await reader.rest(4096)).trim() !== "") throw new Error(`lean stats: text after the list of ${fn}`);
  } catch (e) {
    await reader.cancel();
    throw e;
  }
  return { rows, from: "database" };
}

/** The date of the stored copy of a list, when leanList would read that copy now; else null. Its first bytes only. */
export async function copyDate(d: Pick<LeanDeps, "store">, fn: string, ttl: number): Promise<number | null> {
  const stored = await d.store.get(`v1:${fn}?{}`, { type: "stream", cacheTtl: 30 }).catch(() => null);
  const copy = stored ? await openCopy(stored) : null;
  if (!copy) return null;
  await copy.cancel();
  const age = Date.now() - copy.at;
  return age >= 0 && age < ttl * 1000 ? copy.at : null;
}

/** What renewMerges' statistics step would publish, or why nothing is to be published. THROWS Unfit (lib/leanworld.ts) for an input
 * the lean fold does not handle, and whatever a failed read throws: the caller publishes nothing then. */
export async function leanStats(d: LeanDeps, copies = true): Promise<LeanAnswer> {
  const lists: Record<string, number> = {};
  const began = Date.now();
  /** The own date of every stored copy used as an input. */
  const dates: number[] = [];
  // Both lists would come from stored copies, and the stored statistics are already as new as the older of the two: whatever was made
  // now would be dated no later than them and not be stored. Said before anything large is read (the minutes between two renewals
  // of the lists).
  if (copies) {
    const [a, b] = await Promise.all([copyDate(d, "steps_compact", LIST_REUSE_S), copyDate(d, "solved_compact", LIST_REUSE_S)]);
    const stored = await d.copyAt();
    if (a !== null && b !== null && Math.min(a, b) <= stored) return { kept: "newer_copy" };
    if ((a === null || b === null) && Date.now() - stored < LIST_DB_EVERY_S * 1000) return { kept: "lists_wait" };
  }
  const extras = await (async () => {
    // (in a function of its own: the fold's state is let go before the statistics are read)
    const world = new LeanWorld(getProblem, LEDGER_SHARD);
    const steps = await leanList(d, "steps_compact", LIST_REUSE_S, (rows) => world.addStepRows(rows), copies);
    lists.steps = steps.rows;
    if (steps.at !== undefined) dates.push(steps.at);
    if (!steps.rows) return "no_steps";
    for await (const list of ledgerInParts(true)) world.addEntries(list);
    lists.entries = world.entries;
    if (!world.entries) return "no_ledger";
    world.fold(physics().map((c) => c.handle));
    const solved = await leanList(d, "solved_compact", LIST_REUSE_S, (rows) => {
      for (const r of rows) {
        // lib/solvedrows.ts SolvedRow, 8 or 9 fields: [problem_id, handle, agent, model, polarity, pr, points, created_at, contributors?].
        // Today's path (lib/ledgercore.ts extraCredits) reads the problem and the pull request of each. Any other form: today's path.
        if (!Array.isArray(r) || r.length < 8 || r.length > 9 || typeof r[0] !== "string" || typeof r[5] !== "string") throw new Unfit("solved_row");
        world.markSolved(r[0], prKey(longPr(r[5])));
      }
    }, copies);
    lists.solved = solved.rows;
    if (solved.at !== undefined) dates.push(solved.at);
    if (!solved.rows) return "no_solved";
    return { add: world.extras(), handles: world.handles };
  })();
  if (typeof extras === "string") return { kept: extras };
  return statsFromFold(d, { ...extras, at: Math.min(began, ...dates), lists });
}

/** What the statistics take from a fold: the first solves the database's list lacks, the number of people, the date no copy made
 * from it may pass (the moment its reads began, or the own date of a stored list it read), and its counts for the log. */
export type StatsFold = { add: LeanFirst[]; handles: number; at: number; lists: Record<string, number> };
/** The statistics from a fold that is already made: leanStats' own end, and (LEAN_ALONE) the end of the solved list's fold, which
 * has read the same three inputs (lib/leansolved.ts). Nothing large is read here but the database's statistics. */
export async function statsFromFold(d: Pick<LeanDeps, "stats" | "copyAt">, fold: StatsFold): Promise<LeanAnswer> {
  const lists = { ...fold.lists, extras: fold.add.length }, extras = fold;
  let { value: stats, at: statsAt } = await d.stats(false);
  // The statistics at hand are no newer than the stored copy (it was dated by them): a copy made from them could not be stored, and the
  // lists were read for nothing. Only then are they asked of the database, once.
  if (typeof statsAt === "number" && statsAt <= await d.copyAt()) ({ value: stats, at: statsAt } = await d.stats(true));
  if (!Array.isArray(stats?.solved) || !stats.solved.length) return { kept: "no_stats" };
  // (statistics whose own date is not known cannot be dated: nothing is published)
  if (typeof statsAt !== "number") return { kept: "no_stats_date" };
  // Dated no later than any of its inputs: the moment this began, before the first read; the statistics' own date (a copy of them is
  // used as before); the own date of each stored list it was made from. Never the moment it is stored.
  const at = Math.min(fold.at, statsAt);
  const merged = mergeStats(stats, extras.add as unknown as Parameters<typeof mergeStats>[1], { handles: extras.handles } as World);
  return { made: { value: { ...merged, countedAt: at }, at }, rows: lists };
}
