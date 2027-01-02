// The online pre-check through the real MCP route, its tool, lib/checkenv.ts and lib/checkcount.ts (real SQL on node:sqlite),
// with a made-up Hugging Face that keeps a list of jobs. Nothing opens a connection. Node 22.6+:
//   node --experimental-strip-types --no-warnings --test tests/checkonline-mcp.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import { desk, rpc, switches, tool } from "./mcp_stub.mjs";

const { checkLock, checkTake } = await import("../lib/checkcount.ts");
const { BIO_RATE_TABLE } = await import("../lib/deskthrottle.ts");
const { CHECK_LIMITS } = await import("../lib/checkonline.ts");
const { joinText } = await import("../lib/join.ts");
const TOKEN = "not-a-real-token-0123456789";

/** D1 as the counters use it. Every answer comes a turn later, so that calls made together do interleave. */
function counters() {
  const sql = new DatabaseSync(":memory:"), later = () => new Promise((r) => setTimeout(r, Math.random() * 3));
  return { sql, prepare: (q) => ({ bind: (...v) => ({
    first: async () => { await later(); return sql.prepare(q).get(...v) ?? null; },
    run: async () => { await later(); return sql.prepare(q).run(...v); },
  }) }) };
}
/** Hugging Face's job list: a job is in the list once it was made. */
function hub() {
  const h = { jobs: [], most: 0, seen: [] };
  globalThis.fetch = async (url, init = {}) => {
    const u = String(url);
    assert.ok(u.startsWith("https://huggingface.co/api/jobs/Left-To-Solve"), u);
    assert.equal(new Headers(init.headers).get("authorization"), `Bearer ${TOKEN}`);
    h.seen.push(init.method ?? "GET");
    await new Promise((r) => setTimeout(r, Math.random() * 5));
    if (init.method === "POST") {
      const spec = JSON.parse(init.body);
      assert.ok(!init.body.includes(TOKEN));
      const job = { id: (h.jobs.length + 1).toString(16).padStart(24, "0"), labels: spec.labels, status: { stage: "SCHEDULING", message: null }, createdAt: new Date().toISOString() };
      h.jobs.push(job);
      h.most = Math.max(h.most, h.jobs.filter((j) => j.status.stage !== "COMPLETED").length);
      return Response.json(job);
    }
    return Response.json(h.jobs.filter((j) => j.status.stage !== "COMPLETED"));
  };
  return h;
}
const env = (globalThis.__mcpEnv ??= {});
function on({ token = TOKEN, db = counters(), via = "1" } = {}) {
  switches("1", "1");
  Object.assign(process.env, { CHECK_ONLINE: "1", CHECK_LEASE_VIA_BEAT: via });
  if (token) env.CHECK_HF_TOKEN = token; else delete env.CHECK_HF_TOKEN;
  env.BIO_DESK_DB = db;
  return { db, h: hub() };
}
let ip = 0;
const from = () => ({ ip: `198.51.100.${++ip}` });
async function take(id, n) {
  const r = await tool("lts_claim_problem", { id, handle: `handle-${id}-${n}`, agent: "a", model: "m", exact: true }, from());
  assert.equal(typeof r.data.lease, "string", JSON.stringify(r.data));
  return r.data.lease;
}
const LEAN = "theorem x : True := trivial\n";
const start = (lease, id = "erdos-1", o = from()) => tool("lts_check_proof", { lease, path: `proofs/${id}.lean`, content: LEAN }, o);

test("one counter for all: calls made together are all counted, a window ends, and no count is an error", async () => {
  const db = counters(), limit = { max: 6, perMs: 3_600_000 }, now = 1_800_000_000_000;
  const got = await Promise.all(Array.from({ length: 40 }, () => checkTake(db, BIO_RATE_TABLE, "check:lease:x", limit, now)));
  assert.equal(got.filter((x) => x === null).length, 6);
  for (const s of got.filter((x) => x !== null)) assert.ok(s > 0 && s <= 3600);
  assert.equal(await checkTake(db, BIO_RATE_TABLE, "check:lease:x", limit, now + 3_600_000), null);
  await assert.rejects(checkTake({ prepare: () => ({ bind: () => ({ first: async () => { throw new Error("overloaded"); } }) }) }, BIO_RATE_TABLE, "k", limit, now));
  // the biology limiter's cleaning (w older than its own window) leaves a day's count alone
  const day = { max: 300, perMs: 86_400_000 };
  await checkTake(db, BIO_RATE_TABLE, "check:all", day, now);
  db.sql.prepare("DELETE FROM bio_rate WHERE w < ?").run(now - 60_000);
  assert.equal(db.sql.prepare("SELECT n FROM bio_rate WHERE k = 'check:all'").get().n, 1);
});

test("one lock for all: one holder at a time, given back or ended by its time, and only by its holder", async () => {
  const db = counters(), now = 1_800_000_000_000, lock = (t) => checkLock(db, BIO_RATE_TABLE, 60_000, t);
  const got = await Promise.all(Array.from({ length: 30 }, () => lock(now)));
  const held = got.filter(Boolean);
  assert.equal(held.length, 1);
  assert.equal(await lock(now + 59_000), null);
  const second = await lock(now + 60_000);          // the first one never gave it back
  assert.ok(second);
  await held[0]();                                  // too late: it is another call's now
  assert.equal(await lock(now + 61_000), null);
  await second();
  assert.ok(await lock(now + 61_000));
});

test("sixty starts at once from ten leases: six jobs at most, one for each lease", async () => {
  const { h, db } = on();
  const leases = await Promise.all(Array.from({ length: 10 }, (_, i) => take("erdos-1", i)));
  for (let round = 0; round < 15 && (round < 2 || h.jobs.length < CHECK_LIMITS.running); round++) {
    const all = await Promise.all(Array.from({ length: 6 }, () => leases).flat().sort(() => Math.random() - 0.5).map((l) => start(l)));
    for (const r of all) assert.ok(r.isError ? ["check_busy", "rate_limited"].includes(r.data.error) : r.data.state === "queued", JSON.stringify(r.data));
  }
  await Promise.all(leases.map((l) => start(l)));   // once more with every place taken
  assert.equal(h.most, CHECK_LIMITS.running); assert.equal(h.jobs.length, CHECK_LIMITS.running);
  assert.equal(new Set(h.jobs.map((j) => j.labels["lts-owner"])).size, CHECK_LIMITS.running);
  assert.equal(db.sql.prepare("SELECT n FROM bio_rate WHERE k = 'check:all'").get().n, CHECK_LIMITS.running);
  // nothing that is kept names an address or a lease
  const kept = JSON.stringify(db.sql.prepare("SELECT k FROM bio_rate").all());
  assert.ok(!kept.includes("198.51.100.")); for (const l of leases) assert.ok(!kept.includes(l));
});

test("the day ends for everyone at 300, whoever asks", async () => {
  const { h, db } = on();
  const lease = await take("erdos-2", 0);
  assert.equal((await start(lease, "erdos-2")).data.state, "queued");
  h.jobs[0].status.stage = "COMPLETED";
  db.sql.prepare("UPDATE bio_rate SET n = ? WHERE k = 'check:all'").run(CHECK_LIMITS.all.max);
  const r = await start(await take("erdos-2", 1), "erdos-2");
  assert.equal(r.data.error, "rate_limited"); assert.match(r.data.hint, /daily limit for everyone/); assert.equal(h.jobs.length, 1);
});

test("no token, no counter, a lease for another problem, no lease: nothing is asked of Hugging Face, and no answer holds the token", async () => {
  let { h } = on({ token: null });
  const lease = await take("erdos-1", "t");
  let r = await start(lease);
  assert.deepEqual([r.http, r.data.error, r.data.counts, h.seen.length], [200, "check_unavailable", false, 0]);
  ({ h } = on({ db: undefined })); env.BIO_DESK_DB = undefined;
  r = await start(lease);
  assert.deepEqual([r.data.error, h.seen.length], ["check_unavailable", 0]);
  ({ h } = on());
  for (const args of [[lease, "erdos-2"], [crypto.randomUUID(), "erdos-1"]]) {
    r = await start(...args);
    assert.ok(r.isError); assert.equal(h.seen.length, 0); assert.ok(!JSON.stringify(r.json).includes(TOKEN));
  }
  globalThis.fetch = async () => new Response(`{"error":"Bearer ${TOKEN}"}`, { status: 401 });
  r = await start(lease);
  assert.equal(r.data.error, "check_unavailable"); assert.ok(!JSON.stringify(r.json).includes(TOKEN));
});

test("a desk whose heartbeat does not name the problem: refused with \"1\", accepted with \"live\"", async () => {
  const beat = desk.beat;
  try {
    desk.beat = (id) => { const { problem, ...b } = beat.call(desk, id); return b; };
    on({ via: "1" });
    const lease = await take("erdos-1", "v");
    assert.ok((await start(lease)).isError);
    on({ via: "live" });
    assert.equal((await start(lease)).data.state, "queued");
    assert.ok((await start(crypto.randomUUID())).isError);
    // leases are free: one address with a new lease each time still ends at its own limits, and the day stays open to others
    const { h, db } = on({ via: "live" }), one = from();
    for (let i = 0; i < 20; i++) { await start(await take("erdos-1", `w${i}`), "erdos-1", one); for (const j of h.jobs) j.status.stage = "COMPLETED"; }
    assert.equal(h.jobs.length, CHECK_LIMITS.address.max);
    db.sql.prepare("DELETE FROM bio_rate WHERE k LIKE 'check:addr:%'").run();
    db.sql.prepare("UPDATE bio_rate SET n = ? WHERE k LIKE 'check:day:%'").run(CHECK_LIMITS.addressDay.max);
    assert.match((await start(await take("erdos-1", "x1"), "erdos-1", one)).data.hint, /address reached the online check's daily/);
    assert.equal((await start(await take("erdos-1", "x2"))).data.state, "queued");
    // the same lease: six an hour, from any address
    const same = await take("erdos-1", "six"); h.jobs.length = 0;
    for (let i = 0; i < 9; i++) { await start(same); for (const j of h.jobs) j.status.stage = "COMPLETED"; }
    assert.equal(h.jobs.length, CHECK_LIMITS.lease.max);
  } finally { desk.beat = beat; }
});

test("the two addresses: the same check over HTTP, and a closed test that nothing names", async () => {
  const { h } = on();
  const door = await import("../app/api/check/route.ts"), one = await import("../app/api/check/[id]/route.ts");
  const post = (lease) => door.POST(new Request("https://example.invalid/api/check", { method: "POST", headers: { "content-type": "application/json", authorization: `Bearer ${lease}`, ...{ "cf-connecting-ip": from().ip } }, body: JSON.stringify({ path: "proofs/erdos-1.lean", content: LEAN }) }));
  const get = (id, lease) => one.GET(new Request(`https://example.invalid/api/check/${id}`, { headers: { authorization: `Bearer ${lease}`, "cf-connecting-ip": from().ip } }));
  const lease = await take("erdos-1", "http");
  process.env.CHECK_ONLINE = "closed";
  assert.ok(!(await rpc("tools/list")).result.tools.some((t) => t.name === "lts_check_proof")); assert.doesNotMatch(joinText(), /\/api\/check/);
  const made = await post(lease), body = await made.json();
  assert.deepEqual([made.status, body.state, body.counts, h.jobs.length], [200, "queued", false, 1]); assert.equal(made.headers.get("cache-control"), "no-store");
  const list = globalThis.fetch;
  globalThis.fetch = async (u, i) => (String(u).endsWith(`/${h.jobs[0].id}`) ? Response.json(h.jobs[0]) : list(u, i));
  assert.equal((await (await get(body.id, lease)).json()).state, "queued");
  assert.equal((await get(body.id, crypto.randomUUID())).status, 404);   // another lease does not read it
  process.env.CHECK_ONLINE = "0"; h.seen.length = 0;
  assert.equal((await post(lease)).status, 404); assert.equal((await get(body.id, lease)).status, 404); assert.equal(h.seen.length, 0);
});

test("the texts name the online check only while it is on", async () => {
  const read = async () => {
    const list = await rpc("tools/list"), init = await rpc("initialize", { protocolVersion: "2025-11-25", capabilities: {}, clientInfo: { name: "t", version: "1" } });
    return [JSON.stringify(list.result.tools.filter((t) => t.name !== "lts_check_proof")), init.result.instructions, joinText(), JSON.stringify((await tool("lts_get_workspace", { id: "erdos-1" })).data),
      JSON.stringify((await tool("lts_submit_proof", { files: [], checked_locally: false })).json)];
  };
  on();
  const names = (await rpc("tools/list")).result.tools.map((t) => t.name);
  assert.ok(names.includes("lts_check_proof"));
  const now = await read();
  for (const [i, t] of now.entries()) if (i < 4) assert.match(t, /lts_check_proof/, String(i));
  assert.match(now[2], /\/api\/check/); assert.match(now[2], /counts/);
  assert.ok(!now.some((t) => t.includes("undefined")));
  // the edition for app directories (/mcp/catalogue) never has it, so its reviewed list stays as it is
  const { catalogueTools, inCatalogue } = await import("../lib/mcp-catalogue.ts");
  assert.equal(inCatalogue("lts_check_proof"), false);
  assert.doesNotMatch(JSON.stringify(catalogueTools((await rpc("tools/list")).result.tools)), /lts_check_proof/);
  process.env.CHECK_ONLINE = "0";
  assert.ok(!(await rpc("tools/list")).result.tools.some((t) => t.name === "lts_check_proof"));
  for (const t of await read()) assert.doesNotMatch(t, /lts_check_proof|\/api\/check/);
});
