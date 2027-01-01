import "server-only";
import { env as cfEnv } from "cloudflare:workers";
import { kvJsonKey } from "@/lib/edgecache";
import type { Leader2 } from "@/lib/db";

/**
 * Nobody's points go down on the all-time board by accident, whichever job makes it (lib/tablesmake.ts from the solved list, lib/db.ts from
 * the whole ledger). Points only grow, so a lower figure means an input that was late or not whole: that person keeps the last board's figures (points, problems and refutations together, never a mix of two boards), and
 * when it is so for more than a few people the board is not stored at all and the last one stays, with its date.
 *
 * A real correction that lowers somebody's points: move BOARD_FLOOR_AFTER to the time of the correction, in a pull request the owner
 * reads. Boards made before it are not compared with.
 */
export const BOARD_FLOOR_AFTER = Date.parse("2027-01-01T00:00:00Z");
/** Up to this many people, or one in a hundred if that is more, may keep the figures of the last board. */
const FEW = 3;
const MAX = 500;

export type StoredBoard = { at: number; value: Leader2[] };
type KV = { get(key: string, opts: { type: "text"; cacheTtl: number }): Promise<string | null> };

/** The stored board of some minutes (none: all time), or null when there is none. Throws when it cannot be read: nothing is stored then. */
export async function storedBoard(key: string): Promise<StoredBoard | null> {
  const t = await (cfEnv as unknown as { DESK_KV?: KV }).DESK_KV?.get(kvJsonKey(key), { type: "text", cacheTtl: 30 });
  if (typeof t !== "string") return null;
  const b = JSON.parse(t) as StoredBoard;
  return Array.isArray(b?.value) ? b : null;
}

export const boardOrder = (a: Leader2, b: Leader2) =>
  b.points - a.points || b.solved - a.solved || b.claims - a.claims || (a.handle < b.handle ? -1 : a.handle > b.handle ? 1 : 0);

/** The all-time board with nobody under the last one (above). Throws when too many would be. */
export function keepPoints(rows: Leader2[], last: StoredBoard | null, after = BOARD_FLOOR_AFTER): Leader2[] {
  if (!last || !(last.at >= after)) return rows;
  const by = new Map(rows.map((r) => [r.handle.toLowerCase(), r]));
  let kept = 0;
  for (const l of last.value) {
    const k = l.handle.toLowerCase(), r = by.get(k);
    if (l.points <= 0 || (r && r.points >= l.points)) continue;
    // (somebody below the last place of a full board is not missing)
    if (!r && rows.length >= MAX && l.points <= rows[rows.length - 1].points) continue;
    kept++;
    by.set(k, { ...(r ?? l), points: l.points, solved: l.solved, disproofs: l.disproofs });
  }
  if (!kept) return rows;
  console.error({ event: "board_points_kept", people: kept });
  if (kept > Math.max(FEW, last.value.length / 100)) throw new Error("lower points for many people: the last board stays");
  return [...by.values()].sort(boardOrder).slice(0, MAX);
}
