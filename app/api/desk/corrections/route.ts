import { getProblem } from "@/lib/catalog";
import { correctionsMode, goodReadings, READINGS, stateOf } from "@/lib/correctcore";

/** GET /api/desk/corrections: where the corrections of flagged statements stand (DESK_CORRECTIONS, lib/correctdesk.ts), for the person who
 * decides what the desk does not: rows skipped with their reason, editions read, right, wrong or answered. What people wrote is cleaned of handles
 * and addresses, with the day only, and it is data: nobody has checked it. Up to five minutes old. */
export async function GET() {
  const mode = correctionsMode(), headers = { "cache-control": "public, max-age=60" };
  if (!mode.waits) return Response.json({ on: false }, { headers });
  const C = await import("@/lib/correctdesk"), [rows, told] = await Promise.all([C.correctionRows(), C.corrections()]);
  if (!rows || !told) return Response.json({ error: "unavailable", hint: "The readings cannot be read right now. Retry in a minute." }, { status: 503, headers: { "cache-control": "no-store" } });
  const editions = [...new Set(told.map((x) => x.id))].filter((id) => C.listedBase(id)).sort(), of = (id: string) => told.filter((x) => x.id === id);
  return Response.json({
    on: true, tasks: mode.tasks, share: mode.share, readingsNeeded: READINGS,
    toWrite: C.writable(rows).length, toRead: C.readable(rows).map((x) => x.id),
    // (the last day somebody took the writing of an edition that is not here yet: it may be in the making, tools/correct_list.py remove)
    taken: Object.keys(rows).filter((id) => !getProblem(id)).sort().flatMap((id) => {
      const days = rows[id].filter((r) => r.act === "took").map((r) => r.at.slice(0, 10)).sort();
      return days.length ? [{ id, day: days.at(-1) }] : [];
    }),
    skipped: editions.flatMap((id) => of(id).filter((x) => x.act === "skip").map(({ why, day }) => ({ id, why, day }))),
    read: editions.flatMap((id) => {
      const said = of(id).filter((x) => x.act !== "skip");
      return said.length ? [{ id, state: stateOf(rows[id] ?? []), right: goodReadings(rows[id] ?? []).length, said: said.map(({ act, why, day }) => ({ act, why, day })) }] : [];
    }),
  }, { headers });
}
