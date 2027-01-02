/**
 * A trial (2 Jan 2027): a share of the steps the desk draws goes first to young ones. The desk draws a step by its points among all
 * the open ones, and most of these are old and were tried often. Whether a young one drawn at random is proved more often is not
 * known: the public feed shows mostly steps asked for by name, many of them out of a few people's own fresh splits.
 *
 * DESK_YOUNG_SHARE (a whole percent, 0 to 80; 0, absent or anything else: off): for this share of the hours of each handle, the steps
 * the desk chooses itself (kind=step and nothing else named, app/api/desk/next) are looked for first among those youngSteps gives.
 * They only go first in the same draw, so every check of a drawn step (main, the site's queue, the claim) is the one it always had, in
 * the same reads; none left: the usual draw. What a step is worth does not change. DESK_TEAM_SHARE (lib/teamup.ts) goes before it.
 *
 * How to compare the two, without the Worker's log: youngTurn is made from the handle and the hour alone, so the public feed
 * (/feed?kind=claim: who took what, and when) tells on which side each claim of a step was: youngTurn under the share, or not.
 * /api/solved tells which of them the same handle then proved. Steps asked for by name are on both sides alike: they make the
 * difference smaller, never turn it round. The log line desk_step_draw has the draws alone.
 *
 * Pure (no Workers imports, no reads), so node --test runs it.
 */
import { joinsTeam } from "@/lib/teamup";

/** The most this may take, whatever the variable says: the old steps are still needed. */
export const YOUNG_MAX = 80;
/** How old a step may be: as for a newcomer (lib/newcomer.ts YOUNG_STEP_MS). */
export const YOUNG_MS = 3 * 86_400_000;

/** The share (0 to 0.8) the Worker variable asks for. */
export function youngShare(v: unknown = process.env.DESK_YOUNG_SHARE): number {
  const s = typeof v === "string" ? v.trim() : "";
  return /^[0-9]{1,2}$/.test(s) ? Math.min(YOUNG_MAX, Number(s)) / 100 : 0;
}

/** A number from 0 (included) to 1, the same for one handle (upper or lower case) during one UTC hour: FNV-1a, then mixed. */
export function youngTurn(handle: string, now: number): number {
  let h = 0x811c9dc5;
  for (const b of new TextEncoder().encode(`${handle.toLowerCase()}|${Math.floor(now / 3_600_000)}`)) h = Math.imul(h ^ b, 0x01000193);
  h = Math.imul(h ^ (h >>> 16), 0x85ebca6b);
  h = Math.imul(h ^ (h >>> 13), 0xc2b2ae35);
  return ((h ^ (h >>> 16)) >>> 0) / 2 ** 32;
}

/** Whether this draw looks there first. Few steps: fewer draws (lib/teamup.ts). */
export const drawsYoung = (turn: number, share: number, steps: number): boolean => joinsTeam(turn, share, steps);

/** A step of a step: two reductions deep or more. */
const DEEP = /\.R\d{1,2}\.H[1-4]\.R\d{1,2}\.H[1-4]$/;
type Row = readonly unknown[] | { id: string; solved?: boolean; created_at?: string };

/**
 * Of the steps the desk could hand out (`open`): under YOUNG_MS old, a step of a step, not split itself, not the last unsolved one of
 * its reduction (the hard core is often left there, lib/newcomer.ts newcomerSteps), no live lease, and not one this handle released
 * lately or many handed back with no progress (`rank`, lib/norepeat.ts).
 * `all`: the whole shared list. `solved`: the desk's solved list, which can be newer. The steps of a reduction come together and a
 * reduction under a young step is younger still, so only the young rows are looked at closely.
 */
export function youngSteps<T extends { id: string }>(all: readonly Row[], open: readonly T[], solved: (id: string) => boolean,
  live: ReadonlyMap<string, number>, now: number, rank?: (id: string) => number): T[] {
  // (dates as the database writes them, ISO in UTC: their first 19 letters sort as the times do)
  const from = new Date(now - YOUNG_MS).toISOString().slice(0, 19);
  const young = new Set<string>(), split = new Set<string>(), left = new Map<string, number>();   // left: per reduction, its unsolved steps
  for (const r of all) {
    const row = Array.isArray(r) ? (r as readonly unknown[]) : null, whole = r as { id: string; solved?: boolean; created_at?: string };
    const at = row ? row[4] : whole.created_at;
    if (typeof at !== "string" || at < from) continue;
    const id = row ? String(row[0]) : whole.id;
    young.add(id);
    split.add(id.slice(0, id.lastIndexOf(".R")));
    if ((row ? row[2] === 1 : whole.solved === true) || solved(id)) continue;
    const of = id.slice(0, id.lastIndexOf(".H"));
    left.set(of, (left.get(of) ?? 0) + 1);
  }
  if (!young.size) return [];
  return open.filter((s) => young.has(s.id) && !split.has(s.id) && DEEP.test(s.id) && (left.get(s.id.slice(0, s.id.lastIndexOf(".H"))) ?? 0) >= 2
    && !((live.get(s.id) ?? 0) > 0) && (!rank || rank(s.id) < 1));
}
