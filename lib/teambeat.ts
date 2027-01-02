import { getLiveMap } from "@/lib/db";
import { getFeed } from "@/lib/team";
import type { TeamNote } from "@/lib/collab";
import { SITE } from "@/lib/site";
import { liveFresh } from "@/lib/teamup";
import { beatNotes, treeTeam } from "@/lib/gather";

/** How long a heartbeat waits for its teammates: past it, the beat as it was. */
const WAIT_MS = 1500;

/**
 * DESK_TEAM_BEAT (lib/gather.ts): what a heartbeat on `id` adds. Reads the list of live leases and, only when others are on the
 * tree, the notes of at most three steps (both are copies the desk already keeps: 45 s and 30 s). Null: nobody, no recent list, or
 * not there in time.
 */
export async function teamBeat(id: string, since: number, own: readonly TeamNote[], now = Date.now()) {
  let timer: ReturnType<typeof setTimeout> | undefined;
  const late = new Promise<null>((res) => { timer = setTimeout(() => res(null), WAIT_MS); });
  const read = (async () => {
    const live = await getLiveMap();
    const mates = liveFresh(live.at) ? treeTeam(id, live, SITE) : null;
    if (!mates) return null;
    const feeds = await Promise.all(mates.team.steps.map((x) => getFeed(x).then((f) => ({ id: x, notes: f.notes }), () => ({ id: x, notes: null }))));
    return { suggest: mates.action, fields: { treeTeam: mates.team, ...beatNotes(own, feeds, since, now) } };
  })();
  read.catch(() => {});
  try { return await Promise.race([read, late]); } finally { clearTimeout(timer); }
}
