/**
 * The counters of the online Lean pre-check (lib/checkonline.ts), in the table bio_rate of the biology desk's database
 * (lib/deskthrottle.ts): one statement each on D1's one primary, so calls made together are all counted. No new table. The
 * biology limiter deletes the rows whose `w` is past; here `w` is the END of a window (there: its start), so a row lives
 * as long as its window does, a day included. Keys start with "check:". Unlike that limiter, this one never lets a call
 * through when it cannot count: it throws, and nothing is checked. No imports but a type, so the tests run it on SQLite.
 */
import type { CounterDb } from "@/lib/deskthrottle";

const TAKE = "INSERT INTO bio_rate (k, w, n) VALUES (?1, ?2, 1) ON CONFLICT(k) DO UPDATE SET " +
  "n = CASE WHEN bio_rate.w = excluded.w THEN bio_rate.n + 1 ELSE 1 END, w = excluded.w RETURNING n";
const LOCK = "INSERT INTO bio_rate (k, w, n) VALUES ('check:lock', ?1, ?2) ON CONFLICT(k) DO UPDATE SET w = excluded.w, n = excluded.n WHERE bio_rate.w <= ?3 RETURNING n";
const FREE = "UPDATE bio_rate SET w = 0 WHERE k = 'check:lock' AND n = ?1";
/** A count slower than this is no count. */
const WAIT_MS = 5_000;

async function within<T>(p: Promise<T>): Promise<T> {
  let timer: ReturnType<typeof setTimeout> | undefined;
  try {
    return await Promise.race([p, new Promise<never>((_, no) => { timer = setTimeout(() => no(new Error("slow counter")), WAIT_MS); })]);
  } finally {
    clearTimeout(timer);
  }
}
async function first(db: CounterDb, table: string, sql: string, v: unknown[]): Promise<{ n: number } | null> {
  const ask = () => db.prepare(sql).bind(...v).first<{ n: number }>();
  return within(ask().catch(async (e) => {
    if (!/no such table/i.test(String((e as Error)?.message ?? e))) throw e;
    await db.prepare(table).bind().run();   // (the biology limiter makes it on its first use)
    return ask();
  }));
}

/** Counts one call of `key`: null when allowed, else the seconds until its window ends. Throws when it cannot count. */
export async function checkTake(db: CounterDb, table: string, key: string, limit: { max: number; perMs: number }, now = Date.now()): Promise<number | null> {
  const end = now - (now % limit.perMs) + limit.perMs;
  const row = await first(db, table, TAKE, [key, end]);
  if (!row || !Number.isInteger(Number(row.n))) throw new Error("no count");
  return Number(row.n) <= limit.max ? null : Math.max(1, Math.ceil((end - now) / 1000));
}

/** The one right to start a job, for `ms` at most: how to give it back, or null when another call has it. Throws when unknown. */
export async function checkLock(db: CounterDb, table: string, ms: number, now = Date.now()): Promise<(() => Promise<void>) | null> {
  const mine = 1 + crypto.getRandomValues(new Uint32Array(1))[0];
  const row = await first(db, table, LOCK, [now + ms, mine, now]);
  if (!row || Number(row.n) !== mine) return null;
  return async () => { await within(db.prepare(FREE).bind(mine).run()); };
}
