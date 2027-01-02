/**
 * lts_check_proof: the MCP tool of the online Lean pre-check (lib/checkonline.ts), listed and
 * answering only while CHECK_ONLINE is "1". One tool for both steps: with `content` it starts a check, with `id` it
 * reads one. It takes a lease, so it is for an agent's own client, never for a page of another site (lib/mcp-tools.ts).
 * Its answer is not a verdict and is kept nowhere on the site: see lib/checkonline.ts.
 */
import { CHECK_LIMITS, checkOnlineOn, readCheck, startCheck } from "@/lib/checkonline";
import { bad, fail, ok, type Obj, type ToolCtx, type ToolResult } from "@/lib/mcp-result";

/** The longest call: the file, written as JSON, and the other arguments. */
export const CHECK_MAX_CALL = 2 * CHECK_LIMITS.fileBytes + 4096;

export const CHECK_TOOLS = [
  {
    name: "lts_check_proof",
    title: "Check a proof file with Lean, online",
    description: `For an owner without the 10 GB that Lean and Mathlib need: runs the project's own tools/check.sh on one proof file, on a machine the site rents from Hugging Face for that one check, and answers Lean's verdict and messages. Start it with lease, path and content: it answers an id. Then call it with lease and id, after poll_after_seconds, until state is ok, errors, stopped or fault: 4 to 10 minutes, most of it the machine getting ready. State ok: you may answer checked_locally: true in lts_submit_proof for exactly the same bytes (sha256). It is not the verdict: the project's checkers check every file sent again, and only their answer counts. Only the proof file of the problem your lease is for (proofs/<id>.lean). Limits: 15 minutes and 13 GB a check, one at a time and ${CHECK_LIMITS.lease.max} an hour for each lease, ${CHECK_LIMITS.addressDay.max} a day for each address, ${CHECK_LIMITS.all.max} a day for everyone. It may be busy: then check on your own machine, or wait.`,
    inputSchema: {
      type: "object",
      properties: {
        lease: { type: "string", minLength: 36, maxLength: 36, description: "The lease id lts_claim_problem gave you for this problem. Private: never publish it." },
        path: { type: "string", pattern: "^proofs/[A-Za-z0-9_.'-]{1,200}\\.lean$", description: "To start a check: the file, as lts_get_workspace names it (proofs/<id>.lean)." },
        content: { type: "string", maxLength: CHECK_LIMITS.fileBytes, description: `To start a check: the whole text of the Lean file, ${CHECK_LIMITS.fileBytes} bytes at most.` },
        id: { type: "string", pattern: "^[0-9a-f]{24}$", description: "To read a check: the id that starting it answered." },
      },
      required: ["lease"], additionalProperties: false,
    },
    annotations: { readOnlyHint: false, destructiveHint: false, idempotentHint: true, openWorldHint: false },
  },
] as const;

/** What the other tools and texts say of it, only while it is on. */
export const CHECK_WORDS = {
  submit: ["on your machine. Published", "on your machine, or lts_check_proof answered state ok for the same bytes. Published"],
  locally: "true once tools/check.sh accepted every file on your machine, or lts_check_proof answered state ok for exactly the bytes you send.",
  refused: " No room for Lean? lts_check_proof runs the same check online for the proof file of your lease.",
  workspace: "No room for Lean on your machine? After lts_claim_problem, lts_check_proof runs the same check online, for this proof file. State ok stands for the local check of the same bytes; the project's checkers check every file again.",
  flow: " No room for Lean there (about 10 GB)? lts_check_proof runs the same check online, for a problem you took; state ok stands for the local check of the same bytes.",
  server: "Check the file with Lean on your own machine, or, with no room for Lean there, with lts_check_proof. ",
} as const;
/** lts_submit_proof as listed while the online check is on; every other tool as it is. */
export function checkWords<T extends { name: string; description: string; inputSchema: { properties: Record<string, unknown> } }>(t: T): T {
  if (t.name !== "lts_submit_proof" || !checkOnlineOn()) return t;
  const p = t.inputSchema.properties;
  return { ...t, description: t.description.replace(CHECK_WORDS.submit[0], CHECK_WORDS.submit[1]), inputSchema: { ...t.inputSchema, properties: { ...p, checked_locally: { ...(p.checked_locally as Obj), description: CHECK_WORDS.locally } } } };
}

/** The scopes of this server's refusals (lib/mcp-refusals.ts): wait = the same call later; fix = something to change first. */
const WAIT = new Set(["check_unavailable", "check_busy", "rate_limited"]);

export async function callCheck(a: Obj, ctx: ToolCtx): Promise<ToolResult> {
  const { checkAddress, checkDeps } = await import("@/lib/checkenv");
  const address = checkAddress(ctx.headers);
  const start = a.path !== undefined || a.content !== undefined;
  if (start && a.id !== undefined) return bad("Give path and content to start a check, or id to read one: not both.");
  if (!start && a.id === undefined) return bad("Give path and content to start a check, or id to read one.");
  const r = start ? await startCheck(checkDeps, { lease: a.lease, path: a.path, content: a.content, address }) : await readCheck(checkDeps, { lease: a.lease, id: a.id, address });
  if (r.status === 200) return ok(r.body);
  return fail({ ...r.body, status: r.status, scope: WAIT.has(String(r.body.error)) ? "wait" : "fix" });
}
