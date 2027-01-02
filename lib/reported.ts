import "server-only";
import CLEARED from "@/data/elsewhere_cleared.json";
import { getElsewhereReports } from "@/lib/db";
import { cachedJSON } from "@/lib/edgecache";
import { openReports, type Cleared } from "@/lib/elsewherestore";
import { toFormalize } from "@/lib/knownopen";

/** The reports the desk reads (lib/db.ts), without those a review cleared: their problems only, one copy a minute in the data
 * centre, for the search and the problem pages. Null when there is none at all: the list could not be read (it has thousands), and the
 * answer says so. */
export const reportedIds = () => cachedJSON<string[] | null>("find3:reported", 60, async () => {
  const ids = Object.keys(openReports(await getElsewhereReports(), (CLEARED as unknown as { entries: Record<string, Cleared> }).entries));
  return ids.length ? ids : null;
});

/** The link reported for a known result or a step of one that stays on offer (lib/knownopen.ts), or null: for the brief. Only theirs are kept. */
export const publishedLink = async (id: string): Promise<string | null> => {
  if (!toFormalize(id)) return null;
  const links = await cachedJSON<Record<string, string>>("find3:published", 60, async () => Object.fromEntries(
    Object.entries(openReports(await getElsewhereReports(), (CLEARED as unknown as { entries: Record<string, Cleared> }).entries)).flatMap(([k, r]) => (toFormalize(k) ? [[k, r.url]] : []))));
  const root = id.replace(/(?:\.R\d{1,2}\.H[1-4])+$/, "");
  return Object.hasOwn(links, id) ? links[id] : Object.hasOwn(links, root) ? links[root] : null;
};
