/**
 * POST /api/check: start an online Lean pre-check of one proof file (lib/checkonline.ts).
 *   body: {"path": "proofs/<id>.lean", "content": "<the file>"}; the lease in the header `Authorization: Bearer <lease>`
 *   (or "lease" in the body). Answers {"id", "state": "queued", "counts": false, …}; then GET /api/check/<id> (a check takes minutes).
 * 404 unless CHECK_ONLINE is "1" or "closed". Not a verdict, stored nowhere: every file sent to /api/submit or in a pull request
 * is checked again by the project's own checkers. For programs: no answer to the pages of other sites.
 */
import { guarded, json } from "@/lib/desk";
import { CHECK_LIMITS, checkDoorOn, startCheck } from "@/lib/checkonline";
import { checkAddress, checkAnswer, checkDeps, checkLease } from "@/lib/checkenv";
import { readCapped } from "@/lib/deskthrottle";

export const dynamic = "force-dynamic";

async function post(req: Request) {
  if (!checkDoorOn()) return json({ error: "not_found" }, 404);
  // (JSON may write one byte as six characters, and the path and lease come with it)
  const max = 2 * CHECK_LIMITS.fileBytes + 4096;
  const text = await readCapped(req, max + 4).catch(() => null);
  if (text === null || new TextEncoder().encode(text).length > max) return json({ error: "too_large", hint: `The online check takes files up to ${CHECK_LIMITS.fileBytes} bytes.`, counts: false }, 413);
  let body: unknown;
  try {
    body = JSON.parse(text);
  } catch {
    body = null;
  }
  if (!body || typeof body !== "object" || Array.isArray(body)) return json({ error: "bad_json", hint: 'The body must be JSON: {"path": "proofs/<id>.lean", "content": "<the file>"}.', counts: false }, 400);
  const b = body as Record<string, unknown>;
  return checkAnswer(await startCheck(checkDeps, { lease: checkLease(req, b), path: b.path, content: b.content, address: checkAddress(req.headers) }));
}

export const POST = guarded(post, { lease: true });
