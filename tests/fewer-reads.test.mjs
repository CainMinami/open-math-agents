// Fewer rows read in D1 (lib/fewerreads.ts, lib/submitstore.ts blobBackfillStep): same answers, and each switch off is the old behaviour.
// Run: node --experimental-strip-types --no-warnings --test tests/fewer-reads.test.mjs
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";
import test from "node:test";

const env = {}, asked = [], ttls = [];
let down = false, core = ["b", "a"], scans = 0;
env.CATALOG = { prepare: (sql) => ({ bind: (match) => ({ all: async () => {
  asked.push(match);
  if (sql.includes("mo_fts")) { if (down) throw new Error("D1 is down"); return { results: [{ n: 7 }] }; }
  return { results: core.map((id) => ({ id })) };
} }) }) };
Object.assign(globalThis, { __env: env, __kept: new Map(), __ttls: ttls, __store: { counts: async () => { scans++; return { queued: 5 }; } } });
const any = (names) => names.map((n) => `export const ${n} = () => null;`).join(" ");
const STUBS = {
  "server-only": "export {};", "cloudflare:workers": "export const env = globalThis.__env;",
  // (as the real one for what matters here: a value is kept by key, a failed computation is not)
  "@/lib/edgecache": `export const cachedJSON = async (k, ttl, f) => { globalThis.__ttls.push([k, ttl]); const m = globalThis.__kept;
    if (!m.has(k)) m.set(k, await f()); return m.get(k); };`,
  "@/lib/catalog": any(["getProblem"]), "@/lib/submissions": any(["getPrList"]), "@/lib/auditstatic": any(["reductionHypotheses"]),
  "@/lib/desk": "export const json = (b, status = 200) => Response.json(b, { status }); export const guarded = (f) => f;",
  "@/lib/submitenv": `export const submitStore = () => globalThis.__store; export const submitLive = async () => true; ${any(["mainIndexMaxAgeMs", "submitLiveStrict", "submitRestoreGuard", "submitRestoreGuardStrict", "submitSeqMark"])}`,
};
registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(STUBS, name)) return { url: `stub:${name}`, shortCircuit: true, format: "module" };
    if (!name.startsWith("@/")) return next(name, ctx);
    const json = name.endsWith(".json");
    const got = next(new URL(`../${name.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, ctx);
    return json ? { ...got, importAttributes: { type: "json" } } : got;
  },
  load: (url, ctx, next) => (url.startsWith("stub:") ? { source: STUBS[url.slice(5)], format: "module", shortCircuit: true } : next(url, ctx)),
});
const { queueCountsTtl, searchWordsTtl } = await import("../lib/fewerreads.ts");
const { catalogSearch } = await import("../lib/d1.ts");
const { D1SubmitStore } = await import("../lib/submitstore.ts");
const { GET } = await import("../app/api/queue/route.ts");

test("the two times: unset, 0 or not a number is the old behaviour, and both are bounded", () => {
  for (const [v, counts, words] of [[undefined, 30, 0], ["0", 30, 0], ["", 30, 0], ["-5", 30, 0], ["5m", 30, 0], ["12", 30, 0], ["300", 300, 300], [" 300 ", 300, 300], ["999999", 900, 86_400]]) {
    Object.assign(env, { QUEUE_COUNTS_TTL: v, SEARCH_WORDS_TTL: v });
    assert.deepEqual([queueCountsTtl(), searchWordsTtl()], [counts, words], String(v));
  }
});

test("GET /api/queue shares its counts for QUEUE_COUNTS_TTL, and live is read each time", async () => {
  const ask = async () => (await GET(new Request("https://site.test/api/queue"))).json();
  for (const [v, ttl] of [[undefined, 30], ["300", 300]]) {
    env.QUEUE_COUNTS_TTL = v; ttls.length = 0;
    assert.deepEqual(await ask(), { enabled: true, live: true, counts: { queued: 5 } });
    assert.deepEqual(ttls, [["submit-counts-v1", ttl]]);
  }
  assert.equal(scans, 1);
});

test("the same words are looked up once, the same ids come back, and off or without a build nothing is kept", async () => {
  const words = async (q, build) => { asked.length = 0; return [await catalogSearch(q, 2000, build), asked.length]; };
  env.SEARCH_WORDS_TTL = "0";
  const before = await words("Prime Gaps", "v1");
  assert.deepEqual(before, [["b", "mo-7", "a"], 2]);
  assert.deepEqual(await words("Prime Gaps", "v1"), before);
  env.SEARCH_WORDS_TTL = "3600";
  assert.deepEqual(await words("Prime Gaps"), before);
  assert.deepEqual(await words("Prime Gaps", "v1"), before);
  assert.deepEqual(await words("prime  gaps!", "v1"), [before[0], 0]);
  assert.equal((await words("gaps prime", "v1"))[1], 2);
  assert.equal((await words("Prime Gaps", "v2"))[1], 2);   // (another catalogue)
});

test("a list read while one index is down is given, as before, and never kept", async () => {
  env.SEARCH_WORDS_TTL = "3600";
  const error = console.error; console.error = () => {};
  try { down = true; assert.deepEqual(await catalogSearch("sidon", 2000, "v1"), ["b", "a"]); } finally { down = false; console.error = error; }
  assert.deepEqual(await catalogSearch("sidon", 2000, "v1"), ["b", "mo-7", "a"]);
});

test("the backfill's retries: the same rows in the same order, from the short list instead of every body", async () => {
  const seen = {};
  for (const retryFirst of [false, true]) {
    const db = new DatabaseSync(":memory:");
    let sqlOf = "", rows = null;
    const mk = (sql, args = []) => ({
      bind: (...a) => mk(sql, a),
      first: async () => db.prepare(sql).get(...args) ?? null,
      all: async () => {
        const results = db.prepare(sql).all(...args);
        if (sql.includes("FROM sub_blob_backfill_retry t")) { sqlOf = sql; rows = results.map((r) => ({ ...r })); }
        return { results };
      },
      run: async () => ({ meta: { changes: Number(db.prepare(sql).run(...args).changes) } }),
      go: () => (/^\s*(SELECT|WITH)/i.test(sql) ? { results: db.prepare(sql).all(...args), meta: {} } : { meta: { changes: Number(db.prepare(sql).run(...args).changes) } }),
    });
    const d1 = { prepare: (sql) => mk(sql), batch: async (all) => all.map((s) => s.go()) };
    const bucket = { put: async () => { throw new Error("not now"); }, get: async () => null };
    const s = new D1SubmitStore(d1, { retryFirst, blobStore: { mode: "hf", bucket } });
    const at = Date.parse("2027-01-02T00:00:00Z"), step = () => s.blobBackfillStep({ batch: 8, now: () => at });
    const error = console.error; console.error = () => {};
    try {
      await step();   // (makes the tables)
      const put = db.prepare("INSERT INTO sub_blobs (sha256, git_blob, size, content, store) VALUES (?, 'g', 3, 'abc', ?)");
      for (let i = 0; i < 400; i++) put.run(String(i).padStart(64, "0"), i % 2 ? "hf" : "d1");
      const again = db.prepare("INSERT INTO sub_blob_backfill_retry (sha256, tries, next_at, reason) VALUES (?, 1, ?, 'x')");
      // due: 10 then 4 (then 6, past the cap of 2); 8 later; 5 already in the bucket; 999 has no body
      for (const [i, t] of [[4, "2027-01-01T02"], [6, "2027-01-01T03"], [10, "2027-01-01T01"], [8, "2027-01-03T00"], [5, "2027-01-01T00"], [999, "2027-01-01T00"]]) again.run(String(i).padStart(64, "0"), `${t}:00:00.000Z`);
      db.exec("UPDATE sub_blob_backfill SET lease_until = NULL");
      await step();
    } finally { console.error = error; }
    seen[retryFirst] = { rows, plan: db.prepare(`EXPLAIN QUERY PLAN ${sqlOf}`).all().map((x) => x.detail) };
  }
  assert.deepEqual(seen.true.rows.map((r) => Number(r.sha256)), [10, 4]);
  assert.deepEqual(seen.true.rows, seen.false.rows);
  assert.match(seen.false.plan[0], /^SCAN b\b/);
  assert.match(seen.true.plan[0], /^SCAN t\b/);
  assert.match(seen.true.plan[1], /^SEARCH b USING INDEX \S+ \(sha256=\?\)/);
});
