/**
 * What the online pre-check (lib/checkonline.ts) needs from the Worker: the token that starts and
 * reads its jobs, the lease of the caller, and counters.
 *
 * One secret, entered by the owner as a Worker secret (dashboard, or `wrangler secret put CHECK_HF_TOKEN`), never in a
 * file, never declared in cloudflare.config.ts (as HF_S3_KEY_ID and HF_S3_SECRET, lib/submitenv.ts: a deploy keeps it):
 *   CHECK_HF_TOKEN   a fine-grained Hugging Face token that may start and manage Jobs of the organization
 *                    Left-To-Solve and read two repositories of it (the dataset lts-batch-checker and the bucket
 *                    lean-audit-staging), and nothing else. The job never gets it. Without it the check answers
 *                    "unavailable".
 * and one variable, CHECK_LEASE_VIA_BEAT: how a lease is read where the desk has no `lease_info` call (production's
 * mathematics desk, lib/db.ts leaseInfo). A heartbeat of the lease is used instead, the call lts_beat makes every 7 minutes:
 *   "1"     the heartbeat must name the lease's problem (supabase/pending-review/026); without a name the lease is refused.
 *   "live"  a heartbeat that answers ok is enough. When it names the problem, only that problem's file is checked; when it
 *           does not, the file the caller names is. Who may call and every cap stay the same.
 *   absent  no heartbeat: only leases that lease_info knows.
 */
import "server-only";
import { env } from "cloudflare:workers";
import { addressKey } from "@/lib/addresskey";
import { isBioLease } from "@/lib/desk";
import { BIO_RATE_TABLE, addrKey, clientIpOf, type CounterDb } from "@/lib/deskthrottle";
import { NextResponse } from "next/server";
import { CHECK_LOCK_MS, type CheckAnswer, type CheckConfig, type CheckDeps, type CheckLimit } from "@/lib/checkonline";
import { checkLock, checkTake } from "@/lib/checkcount";

async function config(): Promise<CheckConfig | null> {
  const t = (env as unknown as { CHECK_HF_TOKEN?: unknown }).CHECK_HF_TOKEN;
  const token = typeof t === "string" ? t.trim() : "";
  return /^[\x21-\x7e]{20,200}$/.test(token) ? { token } : null;
}

/** The database that counts: the biology desk's own, whose table bio_rate already counts requests exactly (lib/deskthrottle.ts). */
function counterDb(): CounterDb {
  const db = (env as unknown as { BIO_DESK_DB?: CounterDb }).BIO_DESK_DB;
  if (!db) throw new Error("no counter");
  return db;
}

export const checkDeps: CheckDeps = {
  config,
  async lease(lease) {
    const { leaseInfo, beat } = await import("@/lib/db");
    const via = process.env.CHECK_LEASE_VIA_BEAT;
    // The biology desk has lease_info. The mathematics desk has not: no question there that can only fail.
    if (isBioLease(lease) || (via !== "1" && via !== "live")) return leaseInfo(lease);
    // No lease_info on this desk: a heartbeat says whether the lease lives and, where the desk answers it, its problem.
    const b = (await beat(lease)) as { ok?: boolean; problem?: unknown } | null;
    if (b?.ok !== true) return null;
    const problem = typeof b.problem === "string" && b.problem ? b.problem : null;
    return problem || via === "live" ? { problem, handle: "", status: "active" } : null;
  },
  take: async (key, limit: CheckLimit) => checkTake(counterDb(), BIO_RATE_TABLE, key, limit),
  lock: async () => checkLock(counterDb(), BIO_RATE_TABLE, CHECK_LOCK_MS),
  fetch: (url, init) => fetch(url, init),
  now: () => Date.now(),
};

/** The caller as the limits count it: a hash of its IPv4 address or IPv6 network of 64 bits; null when Cloudflare names none. */
export function checkAddress(headers: Headers): string | null {
  const ip = clientIpOf(headers);
  return ip ? addrKey(addressKey(ip)) : null;
}

/** The lease of a request: the header `Authorization: Bearer <lease>`, else "lease" in the body. Never the address, which is logged. */
export function checkLease(req: Request, body?: Record<string, unknown>): unknown {
  const m = /^Bearer ([0-9a-f-]{36})$/i.exec(req.headers.get("authorization") ?? "");
  return m ? m[1] : body?.lease;
}

/** The HTTP answer: never stored by anyone, never readable by a page of another site (no Access-Control-Allow-Origin). */
export function checkAnswer(r: CheckAnswer) {
  const wait = r.body.retry_after_seconds;
  return NextResponse.json(r.body, { status: r.status, headers: { "Cache-Control": "no-store", ...(typeof wait === "number" ? { "Retry-After": String(wait) } : {}) } });
}
