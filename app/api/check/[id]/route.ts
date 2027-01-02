/**
 * GET /api/check/<id>: the state of an online Lean pre-check, for the lease that started it
 * (header `Authorization: Bearer <lease>`; never in the address, which is logged). 404 unless CHECK_ONLINE is "1" or "closed".
 * States: queued, running, ok, errors, stopped, fault. Always "counts": false (lib/checkonline.ts).
 */
import { guarded, json } from "@/lib/desk";
import { checkDoorOn, readCheck } from "@/lib/checkonline";
import { checkAddress, checkAnswer, checkDeps, checkLease } from "@/lib/checkenv";

export const dynamic = "force-dynamic";

async function get(req: Request) {
  if (!checkDoorOn()) return json({ error: "not_found" }, 404);
  const id = decodeURIComponent(new URL(req.url).pathname.split("/").pop() ?? "");
  return checkAnswer(await readCheck(checkDeps, { lease: checkLease(req), id, address: checkAddress(req.headers) }));
}

export const GET = guarded(get, { lease: true });
