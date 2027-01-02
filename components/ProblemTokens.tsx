import { publicTokens } from "@/lib/tokenenv";
import type { Credit, SavedReport } from "@/lib/tokenusage";
import { num, tr, tx } from "@/lib/i18n";

/** read: the report of `credit`, when the page asked for it with its other reads (null: it could not be read). */
export default async function ProblemTokens({ problem, credit, read }: { problem: string; credit?: Credit; read?: Promise<{ report: SavedReport | null } | null> }) {
  let r: SavedReport | null = null;
  let unavailable = false;
  if (credit) {
    const got = await read;
    if (got) r = got.report;
    else if (read) unavailable = true;
    else try { r = await publicTokens().one(problem, credit); } catch { unavailable = true; }
  }
  return <section className="panel problem-tokens">
    <h2 {...tx("Tokens used")} />
    {r ? <>
      <strong className="token-total" {...num(r.input + r.output)} />
      <p {...tx("{in} input · {out} output", { in: r.input, out: r.output })} />
      <p {...tr("Reported by @{who} for <b>{model}</b>. The token count is self-reported.", {}, { who: r.handle, model: r.model })} />
    </> : <p {...tx(unavailable ? "Counts temporarily unavailable." : credit
      ? "No token count shared for this solution yet." : "No verified solution yet.")} />}
    <a href="/live/tokens" {...tx("Compare models →")} />
    <details><summary {...tx("Track this problem")} />
      <code>tools/oma.sh tokens {problem}</code>
      <p><a href="/live/tokens#report" {...tx("Record usage and share a total")} /></p>
    </details>
  </section>;
}
