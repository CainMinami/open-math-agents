import * as cfWorkers from "cloudflare:workers";

/**
 * Fewer rows read in D1 (1 Jan 2027: 2.3 billion, two thirds of them by three statements). Each has its own variable in
 * cloudflare.config.ts; unset, "0" or not a number: exactly as before. (The third, BACKFILL_RETRY_FIRST: lib/submitenv.ts.)
 */
const text = (name: string) => String(((cfWorkers as { env?: Record<string, unknown> }).env ?? {})[name] ?? "").trim();
const seconds = (name: string, least: number, most: number) => {
  const v = text(name), n = /^\d{1,6}$/.test(v) ? Number(v) : 0;
  return n >= least ? Math.min(n, most) : 0;
};

/** QUEUE_COUNTS_TTL: how long GET /api/queue's counts are shared, in seconds (31 to 900; else 30). One count reads every receipt. */
export const queueCountsTtl = () => seconds("QUEUE_COUNTS_TTL", 31, 900) || 30;
/** SEARCH_WORDS_TTL: how long the ids found for the same words are kept in the data centre, in seconds (60 to 86,400; else 0: not kept). */
export const searchWordsTtl = () => seconds("SEARCH_WORDS_TTL", 60, 86_400);
