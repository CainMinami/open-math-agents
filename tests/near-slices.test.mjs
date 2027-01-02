// (NEAR_SLICES) One problem's rows out of slices of the large lists cut in the data centre (lib/nearslices.ts): the same rows, in the same
// order, as from the whole copies; never from a copy that is not the data centre's current one; the whole copy whenever a slice is not as expected.
// Run: node --experimental-strip-types --no-warnings --test tests/near-slices.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

const root = new URL("../", import.meta.url);
const STUBS = {
  "cloudflare:workers": "export const env = globalThis.__env; export function waitUntil(p) { globalThis.__pending.push(p.catch(() => {})); }",
  "server-only": "",
  "@/lib/biology": "export const biologyProblem = () => null;",
  "@/lib/deskd1": "export const bioLeaseId = () => '', d1Api = null, d1CreditBatch = null, isBioLease = () => false; export class D1Refused extends Error {}",
  "@/lib/ledger": "throw new Error('the ledger is not read in this test');",
};
registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(STUBS, name)) return { url: `stub:${name}`, shortCircuit: true, format: "module" };
    if (name.startsWith("@/")) return next(new URL(`${name.slice(2)}.ts${new URL(ctx.parentURL).search}`, root).href, ctx);
    return next(name, ctx);
  },
  load(url, ctx, next) {
    if (url.startsWith("stub:")) return { source: STUBS[url.slice(5).split("?")[0]], shortCircuit: true, format: "module" };
    return next(url, ctx);
  },
});
Object.assign(process.env, { SUPABASE_URL: "https://db.test", SUPABASE_PUBLISHABLE_KEY: "k", OMA_DB_SECRET: "s" });
globalThis.__pending = [];
const kv = new Map(), colo = new Map(), asked = [];
const env = { LIST_PARTS: "1", LIVE_COPY: "1", NEAR_SLICES: "1", DESK_KV: {
  async get(k, o) { const t = kv.get(k); return t === undefined ? null : o?.type === "stream" ? new Response(t).body : t; },
  async put(k, v) { kv.set(k, typeof v === "string" ? v : new TextDecoder().decode(v)); },
} };
globalThis.__env = env;
const pathOf = (r) => decodeURIComponent(new URL(r.url).pathname);
globalThis.caches = { default: {
  async match(r) { const k = pathOf(r), t = colo.get(k); asked.push(k); return t === undefined ? undefined : new Response(t); },
  async put(r, res) { colo.set(pathOf(r), await res.text()); },
  async delete(r) { return colo.delete(pathOf(r)); },
} };
globalThis.fetch = async (_u, init) => { const { p_fn } = JSON.parse(init.body); return Response.json(p_fn === "steps" ? null : []); };
let now = Date.parse("2027-01-02T08:00:00Z");
Date.now = () => now;
const settle = async () => { while (globalThis.__pending.length) await Promise.all(globalThis.__pending.splice(0)); };

let n = 0;
const isolate = () => import(`../lib/db.ts?i=${++n}`);
const { SLICES, sliceOf, cut, ROWS, STATS_SOLVED } = await import("../lib/nearslices.ts");
const { sharedText } = await import("../lib/edgecache.ts");
const { nearRows, nearObjects, nearKey } = await import("../lib/nearrows.ts");
const L = await import("../lib/listparts.ts");

// ---- lists like the real ones
let seed = 7;
const rnd = (k) => (seed = (Math.imul(seed, 1103515245) + 12345) >>> 0, (seed >>> 8) % k);
const TOPS = [...Array.from({ length: 300 }, (_, i) => `Erdos${i}`), ...Array.from({ length: 300 }, (_, i) => `mo-${i * 7}`), "Erdős", "a\"b", "back\\slash", "k", "k2", "Green55", "x'y"];
const ids = TOPS.flatMap((t, i) => [t, `${t}.v_${i}`, ...Array.from({ length: rnd(9) }, (_, j) => `${t}.v_${i}.R${1 + (j % 3)}.H${1 + j}`)]);
const shuffled = ids.map((id) => [rnd(1e6), id]).sort((a, b) => a[0] - b[0]).map((x) => x[1]);
const solvedRows = (list) => list.map((id, i) => [id, `user${i % 40}`, i % 3 ? "claude-code" : null, null, i % 9 ? 0 : 1, `g:${1000 + i}`, 3, new Date(now - i * 60000).toISOString(), ...(i % 11 ? [] : [["ann", "bob]},{["]])]);
const statsRows = (list) => list.map((id, i) => ({ problem_id: id, polarity: i % 9 ? "proof" : "disproof", countable: true }));
const stepRows = ids.filter((id) => /\.H\d+$/.test(id)).map((id, i) => [id, 3, i % 2, `user${i % 40}`, new Date(now - i * 60000).toISOString(), `g:${i}`]);
const SOLVED = "ledger-merged-solved:c1", STATS = "ledger-merged-stats", J = "/__json_cache/", STEPS = "/__desk_cache/steps_compact?{}";
const json = (at, value) => JSON.stringify({ at, value });
function store(at, list, where = [colo, kv]) {
  const rows = solvedRows(list), gen = `${at}.w${n}x${rnd(1e6)}`, parts = [];
  let from = 0;
  for (const [i, size] of L.partSizes(rows.length, 700).entries()) {
    const part = rows.slice(from, from + size), t = json(at, part); from += size;
    parts.push({ k: `${gen}.${i}`, rows: size, chars: t.length, bytes: Buffer.byteLength(t), near: L.routeOf(Uint32Array.from(part, (r) => L.nearHash(nearKey(r[0])))) });
    for (const m of where) m.set(m === kv ? `json1:${SOLVED}:part:${gen}.${i}` : `${J}${SOLVED}:part:${gen}.${i}`, t);
  }
  for (const m of where) {
    m.set(m === kv ? `json1:${SOLVED}:parts` : `${J}${SOLVED}:parts`, json(at, { v: 1, rows: rows.length, gen, parts }));
    m.set(m === kv ? `json1:${STATS}` : `${J}${STATS}`, json(at, { liveAgents: 3, top: [{ problem_id: "k" }], solved: statsRows(list), other: [{ problem_id: "k" }] }));
  }
}
const storeSteps = (at, rows = stepRows) => colo.set(STEPS, json(at, rows));
function fresh(list = shuffled) { kv.clear(); colo.clear(); store(now, list); storeSteps(now); }
const read = async (id, db) => {
  db ??= await isolate();
  const out = { solved: await db.getSolvedNearKept(id), stats: await db.getStatsSolvedNear(id, true), steps: await db.getStepsNear(id) };
  return JSON.parse(JSON.stringify(out));
};
const whole = async (id) => { env.NEAR_SLICES = "0"; try { return await read(id); } finally { env.NEAR_SLICES = "1"; } };
const WHOLE = (k) => /:part:|^\/__desk_cache\/steps_compact/.test(k);
/** Two readers: the first leaves a mark, the second cuts. */
const warm = async (id = "k") => { await read(id); await settle(); await read(id); await settle(); };
const slicesIn = () => [...colo.keys()].filter((k) => /near1:.*:\d+$/.test(k));

test("cut: every row once, in its id's slice, in the list's order, and each slice reads as the list does", () => {
  const rows = solvedRows(shuffled), texts = [json(5, rows.slice(0, 900)), json(5, rows.slice(900))], got = [...cut(5, texts, ROWS, rows.length)];
  assert.equal(got.length, SLICES);
  assert.equal(got.reduce((k, t) => k + JSON.parse(t).value.length, 0), rows.length);
  got.forEach((t, s) => { for (const r of JSON.parse(t).value) assert.equal(sliceOf(r[0]), s); });
  const st = json(5, { top: [{ problem_id: "k" }], solved: statsRows(shuffled), other: [1] }), cuts = [...cut(5, [st], STATS_SOLVED)], steps = json(5, rows);
  for (const id of [...TOPS, "none", "Erdos1.v_1.R1.H1"]) {
    assert.deepEqual(nearRows(sharedText(got[sliceOf(id)]), nearKey(id)).rows, nearRows(sharedText(steps), nearKey(id)).rows, id);
    assert.deepEqual(nearObjects(sharedText(cuts[sliceOf(id)]), "solved", nearKey(id)), nearObjects(sharedText(st), "solved", nearKey(id)), id);
  }
  assert.deepEqual([...cut(5, texts, ROWS, rows.length + 1)], [], "not the number of rows the list says: not cut");
  for (const bad of ['{"at":5,"value":[]}', '{"at":5,"value":[{"id":1}]}', texts[0].slice(0, -2), ""]) assert.deepEqual([...cut(5, [bad], ROWS)], []);
});

test("the same answers from slices as from the whole copies, and no whole copy read for them", async () => {
  fresh();
  const first = ids.filter((_, i) => i % 23 === 0).concat("none", "k", "k2.v_1", 'a"b', "back\\slash", "Erdős"), before = [];
  for (const id of first) before.push(await whole(id));
  await warm();
  assert.equal(slicesIn().length, 3 * SLICES);
  for (const [i, id] of first.entries()) {
    asked.length = 0;
    assert.deepEqual(await read(id), before[i], id);
    // (the first bytes of each copy are looked at, never a part; the steps' copy once, for its date)
    assert.deepEqual(asked.filter((k) => k.includes(":part:")), [], id);
    assert.equal(asked.filter((k) => k === STEPS).length, 1, id);
  }
  assert.ok(before.some((b) => b.solved.rows.length && b.stats.length && b.steps.length), "the lists have rows near these ids");
});

test("one reader alone in a data centre cuts nothing; the second does", async () => {
  fresh();
  await read("k"); await settle();
  assert.equal(slicesIn().length, 0);
  await read("k"); await settle();
  assert.equal(slicesIn().length, 3 * SLICES);
});

test("a problem solved since is never hidden by a slice: once the data centre has the new list, the old list's slices are not read", async () => {
  const id = "Erdos5.v_5", without = shuffled.filter((x) => x !== id);
  fresh(without);
  storeSteps(now, stepRows.filter((r) => r[0] !== "k.v_9.R1.H1"));
  await warm();
  assert.equal((await read(id)).solved.rows.some((r) => r.problem_id === id), false);
  const old = slicesIn().length;
  now += 1000;
  store(now, [id, ...without]); storeSteps(now, [["k.v_9.R1.H1", 3, 1, "ann", "2027-01-02T08:00:00Z", "g:1"], ...stepRows]);
  const got = await read(id);
  assert.ok(got.solved.rows.some((r) => r.problem_id === id) && got.stats.some((r) => r.problem_id === id));
  assert.ok((await read("k")).steps.some((s) => s.id === "k.v_9.R1.H1" && s.solved));
  assert.equal(slicesIn().length, old, "the old slices were there all the while");
});

test("two lists of the same date, stored by two attempts, are never mixed", async () => {
  const id = "Erdos5.v_5";
  fresh(shuffled.filter((x) => x !== id)); await warm();
  store(now, shuffled);
  assert.ok((await read(id)).solved.rows.some((r) => r.problem_id === id));
});

test("past the age limit a slice is not read: the network's newer copy is, as without the switch", async () => {
  const id = "Erdos5.v_5", without = shuffled.filter((x) => x !== id);
  fresh(without); await warm();
  now += 301_000;
  store(now - 1000, shuffled, [kv]);
  asked.length = 0;
  const got = await read(id);
  assert.ok(got.solved.rows.some((r) => r.problem_id === id) && got.stats.some((r) => r.problem_id === id));
  assert.ok(!asked.some((k) => /near1:ledger.*:\d+$/.test(k)));
});

test("a slice missing, cut short, of another date or not a list: the whole copy answers", async () => {
  const id = "Erdos5.v_5";
  for (const spoil of [(k) => colo.delete(k), (k) => colo.set(k, colo.get(k).slice(0, -9)), (k) => colo.set(k, colo.get(k).replace(/"at":\d+/, '"at":1')), (k) => colo.set(k, "<html>")]) {
    fresh(); const want = await whole(id); await warm();
    for (const k of slicesIn()) spoil(k);
    assert.deepEqual(await read(id), want);
  }
});

test("the desk's own reads (60 s) do not come here, and \"0\" or nothing is as before", async () => {
  fresh(); await warm();
  asked.length = 0;
  const db = await isolate();
  await db.getStepRows(60, "k");
  await db.getSolvedNear("k");   // (not `old`: certificates and the lists that must be exact)
  assert.ok(!asked.some((k) => k.includes("near1:")) && asked.some(WHOLE));
  for (const v of ["0", undefined, "on"]) {
    fresh(); env.NEAR_SLICES = v;
    try { asked.length = 0; await warm(); assert.ok(!asked.some((k) => k.includes("near1:")) && !slicesIn().length); } finally { env.NEAR_SLICES = "1"; }
  }
});

test("the setting stands in cloudflare.config.ts (a merge dropped it once, on 2 Jan 2027)", async () => {
  const { readFileSync } = await import("node:fs");
  assert.match(readFileSync(new URL("../cloudflare.config.ts", import.meta.url), "utf8"), /^\s*NEAR_SLICES: bindings\.text\("[01]"\),$/m);
});
