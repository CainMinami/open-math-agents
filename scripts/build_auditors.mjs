// data/gen/auditors.json: the Auditor track of /contributors, as its table takes it. It changes only with a build (the review files and the
// catalogue are the repository's), so it is counted here, by the site's own functions (lib/auditors.ts), and the page need not load the whole
// catalogue and 20 MB of review files for it. Run by scripts/build_data.mjs, once the catalogue is written.
import fs from "node:fs";
import { registerHooks } from "node:module";

const STUBS = { "server-only": "", "@/lib/d1": "export const catalogSearch = async () => [], problemDetail = null, problemDetails = null, excerpts = null;" };
/** The modules of lib/ under plain Node: the "@/" names, JSON, the built .txt files as text, and no database. */
export function siteModules(root) {
  return registerHooks({
    resolve(s, c, next) {
      if (Object.hasOwn(STUBS, s)) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
      return s.startsWith("@/") ? next(new URL(/\.\w+(\?raw)?$/.test(s) ? s.slice(2) : `${s.slice(2)}.ts`, root).href, c) : next(s, c);
    },
    load(u, c, next) {
      if (u.startsWith("stub:")) return { format: "module", source: STUBS[u.slice(5)], shortCircuit: true };
      if (/\.txt(\?|$)/.test(u)) return { format: "module", source: `export default ${JSON.stringify(fs.readFileSync(new URL(u.split("?")[0]), "utf8"))};`, shortCircuit: true };
      return next(u, u.endsWith(".json") ? { ...c, importAttributes: { type: "json" } } : c);
    },
  });
}

/** The first 100 auditors: [handle, findings, misstated, known, settled, checks, confirmations, stake]. */
export async function auditorRows(root) {
  const hooks = siteModules(root);
  try {
    const { getAuditors } = await import(new URL("lib/auditors.ts", root).href);
    return getAuditors().slice(0, 100).map((r) => [r.handle, r.findings, r.misstated, r.known, r.settled, r.checks, r.confirmations, r.stake]);
  } finally {
    hooks.deregister();
  }
}

export async function build(root) {
  fs.writeFileSync(new URL("data/gen/auditors.json", root), JSON.stringify(await auditorRows(root)) + "\n");
}
