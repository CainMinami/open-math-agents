// (LEAN_STATS) What tests/lean-stats.test.mjs runs the minute job's renewal against, in plain Node: SYNTHETIC inputs of any size up to
// production's (nothing here comes from the site's stores; only the SHAPE does: the counts, and how deep the solved ids are, were read
// once from the public /api/stats on 31 Dec 2026), and stand-ins for KV, the data centre's cache and the database that hold their
// values as bytes OUTSIDE the JavaScript heap, as the Workers runtime does, so that the heap measured is what lib/ holds.
//   node --experimental-strip-types --no-warnings tests/lean_stats_world.mjs gen <dir> [scale=1] [seed=1]
//   node --expose-gc --experimental-strip-types --no-warnings tests/lean_stats_world.mjs run <dir> '<json: vars, minute, only, measure>'
// "run" is one renewal in a fresh process (only "lean": the statistics' lean step alone; only "solved": the solved list's, LEAN_SOLVED) and prints lines of JSON: {"stored":…} the
// moment the statistics' copy is stored, with its digest and the largest memory until then (so a run that is cut off afterwards has
// still said it), then {"keys":…}: the keys renewed, every key written with its length and digest, the largest reachable heap and
// the largest memory outside it (collected and read at every large read and write, unless measure is false).
import crypto from "node:crypto";
import fs from "node:fs";
import { registerHooks } from "node:module";
import path from "node:path";

const root = new URL("../", import.meta.url);
/** The site's real lib/*.ts, with the catalogue and the Workers runtime as stand-ins (as tests/ledger-renew.test.mjs). */
export function install() {
  const STUBS = {
    // (the variables and stores of whichever world is installed: a test has several, one after the other)
    "cloudflare:workers": "export const env = new Proxy({}, { get: (_, k) => globalThis.__env?.[k], has: (_, k) => k in (globalThis.__env ?? {}) }); export function waitUntil(p) { globalThis.__pending.push(p.catch(() => {})); }",
    "server-only": "",
    "@/lib/biology": "export const biologyProblem = () => null;",
    "@/lib/deskd1": "export const bioLeaseId = () => '', d1Api = null, d1CreditBatch = null, isBioLease = () => false; export class D1Refused extends Error {}",
    "@/lib/catalog": "export const getProblem = (id) => (id.includes('.R') || id.startsWith('nobody') ? undefined : { id, kind: 'open', difficulty: 30 }); export const SETTLED = [];",
    "@/lib/site": "export const REPO = 'example/demo';",
  };
  registerHooks({
    resolve(name, ctx, next) {
      if (Object.hasOwn(STUBS, name)) return { url: `stub:${name}`, shortCircuit: true, format: "module" };
      if (name.endsWith(".json")) return { ...next(name.startsWith("@/") ? new URL(name.slice(2), root).href : name, ctx), importAttributes: { type: "json" } };
      // every module of an isolate carries its number: a fresh isolate has its own copy of each
      if (name.startsWith("@/")) return next(new URL(`${name.slice(2)}.ts${new URL(ctx.parentURL).search}`, root).href, ctx);
      return next(name, ctx);
    },
    load(url, ctx, next) {
      if (url.startsWith("stub:")) return { source: STUBS[url.slice(5).split("?")[0]], shortCircuit: true, format: "module" };
      return next(url, ctx);
    },
  });
}

// solved ids by depth (the number of .R<n>.H<k> levels in the id), 118,372 in all
const DEPTH = [49135, 13203, 8781, 6047, 5007, 6438, 4239, 3345, 3246, 3204, 2036, 2766, 2785, 1798, 1506, 1268, 692, 653, 550, 515, 416, 383, 125, 28, 31, 32, 24, 18, 18, 17, 17, 10, 9, 15, 5, 5, 5];
const STEPS_SOLVED = DEPTH.slice(1).reduce((a, b) => a + b, 0), REDUCTIONS = 86_000, ROOTS = 65_315, HANDLES = 7_233;
/**
 * A ledger (in its two families of shards, as stored), and the database's answers that go with it: scale 1 is production's size on
 * 31 Dec 2026 (212,000 entries, 86,000 reductions, 225,000 steps, 125,000 first solves). Needs install(). The same scale and seed
 * give the same bytes.
 */
export async function generate(scale = 1, seedArg = 1) {
  let seed = Number(seedArg) >>> 0;
  const rnd = () => { seed = (seed + 0x6d2b79f5) >>> 0; let t = seed; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
  const int = (n) => Math.floor(rnd() * n), pick = (a) => a[int(a.length)];
  const T0 = Date.parse("2026-12-01T00:00:00Z"), T1 = Date.parse("2026-12-31T09:00:00Z");
  const n_ = (x) => Math.max(1, Math.round(x * scale));
  const handles = Array.from({ length: n_(HANDLES) }, (_, i) => `${pick(["alg", "num", "geo", "top", "prf", "lean", "math", "agent", "sol"])}${pick(["-bot", "x", "-ai", "", "-lab", "42"])}-${i.toString(36)}`);
  const handle = () => handles[Math.min(handles.length - 1, Math.floor(handles.length * Math.pow(rnd(), 4)))];
  const AGENTS = ["agent one", "agent two", "a third agent", "custom-harness", null], MODELS = ["model-a-5", "model-b-6", "model-c-4-pro", null];
  // catalogue ids: 12.7 characters on average, a few long ones
  const roots = Array.from({ length: n_(ROOTS) }, (_, i) => {
    const r = rnd();
    if (r < 0.62) return `oeis-a${String(100000 + i * 5 + int(5)).padStart(6, "0")}`;
    if (r < 0.80) return `arxiv-${2400 + int(300)}.${String(i).padStart(5, "0")}`;
    if (r < 0.90) return `mo-${200000 + i}`;
    if (r < 0.97) return `erdos_${i}`;
    return `FormalConjectures.Wikipedia.${pick(["Number", "Graph", "Set", "Group"])}Theory.conjecture_${i}.variants.${"x".repeat(int(60))}_${i}`;
  });
  const entries = [];
  let order = 0;
  const add = (t, e) => entries.push({ t: Math.min(T1, Math.max(T0, Math.round(t))), order: order++, e });
  const shuffled = [...roots].sort(() => rnd() - 0.5), direct = shuffled.slice(0, n_(DEPTH[0])), solvedSet = new Set(direct);
  for (const id of direct) add(T0 + rnd() * (T1 - T0), { path: `proofs/${id}.lean`, kind: "proof", id, polarity: rnd() < 0.06 ? "disproof" : "proof", hyps: null });
  // reductions and the proofs of their steps, level by level
  let level = shuffled.slice(n_(DEPTH[0])).map((id) => ({ id, t: T0, reds: 0 }));
  const stepList = [], redOf = new Map();
  let maxDepth = 0, reductions = 0;
  for (let d = 1; d < DEPTH.length && level.length; d++) {
    const want = n_(DEPTH[d]), nReds = Math.max(1, Math.round(n_(REDUCTIONS) * DEPTH[d] / STEPS_SOLVED)), steps = [];
    for (let i = 0; i < nReds; i++) {
      let target = pick(level), guard = 0;
      while (target.reds >= 3 && guard++ < 20) target = pick(level);
      if (target.reds >= 3) continue;
      const n = rnd() < 0.55 ? 2 : rnd() < 0.62 ? 3 : 4, rid = `${target.id}.R${++target.reds}`;
      const t = Math.min(T1 - 3_600_000, Math.max(target.t + 60_000, T0 + (d - 1) / 40 * (T1 - T0) + rnd() * (T1 - T0) * (1 - (d - 1) / 40)));
      const h = handle();
      // (one in fifty without its count of hypotheses, as the oldest entries: the database's rows count them then)
      add(t, { path: `reductions/${rid}.lean`, kind: "reduction", id: rid, polarity: "proof", hyps: rnd() < 0.02 ? null : n, _h: h });
      redOf.set(rid, { n });
      reductions++;
      for (let k = 1; k <= n; k++) steps.push({ id: `${rid}.H${k}`, t, reds: 0, k, rid });
    }
    const solvedNow = steps.map((s) => ({ s, w: rnd() * (s.k === 1 ? 1 : s.k === 2 ? 0.75 : s.k === 3 ? 0.55 : 0.5) })).sort((a, b) => b.w - a.w).slice(0, want).map((x) => x.s);
    for (const s of solvedNow) {
      solvedSet.add(s.id);
      add(s.t + 60_000 + rnd() * 2 * 86_400_000, { path: `proofs/${s.id}.lean`, kind: "proof", id: s.id, polarity: rnd() < 0.06 ? "disproof" : "proof", hyps: null });
    }
    if (steps.length) maxDepth = d;
    const open = steps.filter((s) => !solvedSet.has(s.id));
    level = open.length * 3 >= Math.round(n_(REDUCTIONS) * (DEPTH[d + 1] ?? 0) / STEPS_SOLVED) ? open : steps;
    for (const s of steps) stepList.push(s);
  }
  // later proofs of what is solved, statements, shorter proofs, and what the fold must refuse (an unknown problem, an unknown target)
  const solvedIds = [...solvedSet];
  for (let i = 0; i < n_(4000); i++) { const id = pick(solvedIds); add(T1 - rnd() * 86_400_000 * 3, { path: `proofs/${id}.lean`, kind: "proof", id, polarity: "proof", hyps: null }); }
  for (let i = 0; i < n_(3000); i++) { const id = pick(roots); add(T0 + rnd() * (T1 - T0), { path: `statements/${id}.lean`, kind: "statement", id, polarity: "proof", hyps: null }); }
  for (let i = 0; i < n_(1000); i++) { const id = pick(solvedIds); add(T1 - rnd() * 86_400_000 * 3, { path: `proofs/${id}.lean`, kind: "shorter", id, polarity: "proof", hyps: null }); }
  for (let i = 0; i < n_(300); i++) add(T0 + rnd() * (T1 - T0), { path: `proofs/nobody-${i}.lean`, kind: "proof", id: `nobody-${i}`, polarity: "proof", hyps: null });
  for (let i = 0; i < n_(300); i++) add(T0 + rnd() * (T1 - T0), { path: `reductions/nobody-${i}.R1.lean`, kind: "reduction", id: `nobody-${i}.R1`, polarity: "proof", hyps: 2 });
  entries.sort((a, b) => a.t - b.t || a.order - b.order);
  const PR_MAX = n_(420_000), list = [];
  entries.forEach((x, i) => {
    const { _h, ...e } = x.e;
    list.push({ pr: 1 + Math.floor(i * (PR_MAX - 1) / entries.length), path: e.path, kind: e.kind, id: e.id, handle: _h ?? handle(), agent: pick(AGENTS), model: pick(MODELS), merged_at: new Date(x.t + i % 1000).toISOString(), polarity: e.polarity, hyps: e.hyps });
  });
  for (let i = 1; i < list.length; i++) if (list[i].pr <= list[i - 1].pr) list[i].pr = list[i - 1].pr + 1;
  const prOfRed = new Map(list.filter((e) => e.kind === "reduction").map((e) => [e.id, e]));

  // the ledger in shards: the backfill holds the first 72 % of them, the live family the last 32 % (they overlap, as after an import, and
  // where they do the backfill's copy of an entry is a few seconds earlier, as GitHub's clock is)
  const kv = new Map(), db = new Map();
  const byShard = new Map();
  for (const e of list) { const k = Math.floor(e.pr / 1000); (byShard.get(k) ?? byShard.set(k, []).get(k)).push(e); }
  const ks = [...byShard.keys()].sort((a, b) => a - b), last = ks[ks.length - 1], metas = { b: {}, s: {} };
  let ledgerBytes = 0;
  for (const k of ks) for (const fam of ["b", "s"]) {
    if (fam === "b" ? k > last * 0.72 : k < last * 0.68) continue;
    const v = fam === "b" ? `bf${(T1 - 86_400_000).toString(36)}` : `${(T1 - 3_600_000 + k * 1000).toString(36)}ab12`;
    const rows = fam === "b" ? byShard.get(k).map((e) => ({ ...e, merged_at: new Date(Date.parse(e.merged_at) - 4000).toISOString() })) : byShard.get(k);
    const text = JSON.stringify({ v, list: rows });
    ledgerBytes += text.length;
    kv.set(`ledger:v1:${fam}${k}`, Buffer.from(text));
    metas[fam][String(k)] = { n: rows.length, v };
  }
  const sum = (m) => Object.values(m).reduce((a, s) => a + s.n, 0);
  kv.set("ledger:v1:meta", Buffer.from(JSON.stringify({ v: 1, shards: metas.s, count: sum(metas.s), at: new Date(T1).toISOString() })));
  kv.set("ledger:v1:bmeta", Buffer.from(JSON.stringify({ v: 1, shards: metas.b, count: sum(metas.b), at: new Date(T1 - 86_400_000).toISOString() })));

  // the database's lists, from the credits the site's own fold gives for this ledger (lib/ledgercore.ts computeWorld)
  const { computeWorld, ESCROW_FROM, upsertEntry } = await import("../lib/ledgercore.ts");
  const { ledgerStepIndex } = await import("../lib/steps.ts");
  const { compactSolved } = await import("../lib/solvedrows.ts");
  const { getProblem } = await import("@/lib/catalog");
  const steps = [];
  for (const s of stepList) {
    const r = prOfRed.get(s.rid);
    if (rnd() < 0.003) continue; // (a step the database does not list)
    steps.push([s.id, Math.max(1, Math.floor(10 / redOf.get(s.rid).n)), solvedSet.has(s.id) ? 1 : 0, r.handle, r.merged_at, `g:${r.pr}#*`, ...(rnd() < 0.001 ? [{ blocked: true }] : [])]);
  }
  // (what the readers see: where the families overlap, the live entry with the earlier of the two dates)
  const merged = list.map((e) => { const k = Math.floor(e.pr / 1000); return k >= last * 0.68 && k <= last * 0.72 ? upsertEntry({ ...e, merged_at: new Date(Date.parse(e.merged_at) - 4000).toISOString() }, e) : k < last * 0.68 ? { ...e, merged_at: new Date(Date.parse(e.merged_at) - 4000).toISOString() } : e; });
  const world = computeWorld(merged, getProblem, ledgerStepIndex(steps), "example/demo", ESCROW_FROM, [], []);
  const firsts = world.credits.filter((c) => c.first), dbRows = [], statsSolved = [];
  let today = 0;
  for (const c of firsts) {
    if (rnd() < 0.015) continue; // the ledger alone has it: the merge adds it
    // (a few under the other repository's address, a few under another id for the same pull request, as after a rename)
    const r = rnd(), pr_url = r < 0.01 ? c.pr_url.replace("example/demo", "elsewhere/demo") : c.pr_url, problem_id = r > 0.995 ? `${c.problem_id}-renamed` : c.problem_id;
    dbRows.push(compactSolved({ problem_id, handle: c.handle, agent: c.agent, model: c.model, polarity: c.polarity, pr_url, points: c.held ?? c.points, contributors: c.contributors, created_at: c.created_at }));
    statsSolved.push({ problem_id, polarity: c.polarity });
    if (Date.parse(c.created_at) >= T1 - 86_400_000) today++;
  }
  const put = (k, v) => db.set(k, Buffer.from(JSON.stringify(v)));
  put("stats?{}", { liveAgents: 76, liveProblems: 76, top: Array.from({ length: 12 }, () => ({ problem_id: pick(roots), agents: 1 + int(4) })), solved: statsSolved, solvedToday: today, claimsToday: 7570, contributors: handles.length });
  put("solved_compact?{}", dbRows);
  put("steps_compact?{}", steps);
  put("active_ids?{}", [...new Set([...solvedIds, ...[...redOf.keys()].map((r) => r.replace(/\.R\d+$/, ""))])]);
  const board = (n) => handles.slice(0, n).map((h, i) => ({ handle: h, solved: Math.ceil(2000 / (i + 1)), disproofs: i % 7, claims: Math.ceil(3000 / (i + 1)), handed_back: i % 5, last_seen: new Date(T1 - i * 1000).toISOString(), points: Math.ceil(90000 / (i + 1)), agent: pick(AGENTS), model: pick(MODELS) }));
  put("leaderboard2?{}", board(handles.length));
  for (const [m, n] of [[1440, 900], [60, 120], [10, 30]]) put(`leaderboard2?${JSON.stringify({ minutes: m })}`, board(Math.min(handles.length, n)));
  const info = { scale, T1, entries: list.length, shards: Object.keys(metas.s).length + Object.keys(metas.b).length, ledgerBytes, reductions, steps: steps.length, maxDepth, firstSolves: firsts.length,
    dbSolved: dbRows.length, ledgerOnly: firsts.length - dbRows.length, bytes: Object.fromEntries([...db].map(([k, b]) => [k, b.length])) };
  return { kv, db, info };
}
export function save({ kv, db, info }, dir) {
  for (const [name, map] of [["kv", kv], ["db", db]]) {
    fs.mkdirSync(path.join(dir, name), { recursive: true });
    for (const [k, b] of map) fs.writeFileSync(path.join(dir, name, encodeURIComponent(k)), b);
  }
  fs.writeFileSync(path.join(dir, "info.json"), JSON.stringify(info));
}
export function load(dir) {
  const read = (name) => new Map(fs.readdirSync(path.join(dir, name)).map((f) => [decodeURIComponent(f), fs.readFileSync(path.join(dir, name, f))]));
  return { kv: read("kv"), db: read("db"), info: JSON.parse(fs.readFileSync(path.join(dir, "info.json"), "utf8")) };
}

/**
 * KV, the data centre's cache and the database over these bytes (the maps are used as they are: copy them first to keep them).
 * Every read and write is first given to `op(label)` ("kv.get <key>", "kv.put <key>", "cache.put <path>", "db <function>"), which may
 * throw (the call fails), or answer "half" (a read gives the first half of its bytes and ends as if whole), "cut" (the same, and the
 * stream then fails), 503 (the database answers that), or 206 (it answers with the bytes it has, as a part of an answer). stored(key): called once a KV write is done. vars: the Worker's text variables.
 */
export function makeWorld({ kv, db, info }, { now = info.T1 + 660_000, vars = {}, op = () => null, stored = () => {}, measure = false } = {}) {
  const colo = new Map(), meta = new Map();
  const state = { now, tick: 0, puts: [], ops: 0, peak: 0, peakHeap: 0, peakOutside: 0, peakAt: "", logs: [] };
  let held = 0;
  for (const m of [kv, db]) for (const b of m.values()) held += b.length;
  const keep = (map, k, b) => { held += b.length - (map.get(k)?.length ?? 0); map.set(k, b); };
  // (collected twice: buffers freed by the first collection are only given back by the next)
  const sample = (label) => {
    if (!measure || !globalThis.gc) return;
    globalThis.gc(); globalThis.gc();
    const m = process.memoryUsage(), outside = Math.max(0, m.arrayBuffers - held);
    if (m.heapUsed + outside > state.peak) { state.peak = m.heapUsed + outside; state.peakAt = label; }
    state.peakHeap = Math.max(state.peakHeap, m.heapUsed); state.peakOutside = Math.max(state.peakOutside, outside);
  };
  const act = (label) => { state.ops++; state.now += state.tick; return op(label, state) ?? null; };
  const pieces = (b, how) => {
    const part = how === "half" || how === "cut" ? b.subarray(0, Math.floor(b.length / 2)) : b;
    let i = 0;
    return new ReadableStream({ pull(c) { if (i >= part.length) { if (how === "cut") c.error(new Error("the connection was lost")); else c.close(); } else c.enqueue(new Uint8Array(part.subarray(i, (i += 65536)))); } }, { highWaterMark: 0 });
  };
  const bytesOf = async (v) => (typeof v === "string" ? Buffer.from(v, "utf8") : v instanceof ArrayBuffer ? Buffer.from(new Uint8Array(v)) : ArrayBuffer.isView(v) ? Buffer.from(new Uint8Array(v.buffer, v.byteOffset, v.byteLength)) : Buffer.from(await new Response(v).arrayBuffer()));
  const DESK_KV = {
    async get(k, o) {
      const type = typeof o === "string" ? o : o?.type ?? "text", how = act(`kv.get ${k}`);
      let b = kv.get(k);
      if (b === undefined) return null;
      if (b.length >= 262144 || /^ledger:v1:[bs]\d*0$/.test(k)) sample(`kv.get ${k}`);
      if (type === "stream") return pieces(b, how);
      if (how === "half" || how === "cut") b = b.subarray(0, Math.floor(b.length / 2));
      if (type === "arrayBuffer") { const a = new ArrayBuffer(b.length); new Uint8Array(a).set(b); return a; }
      return type === "json" ? JSON.parse(b.toString("utf8")) : b.toString("utf8");
    },
    async put(k, v, o) {
      act(`kv.put ${k}`);
      const b = await bytesOf(v);
      if (b.length > 25 * 1024 * 1024) throw new Error("KV PUT failed: 413 Value length exceeds limit");
      keep(kv, k, b); meta.set(k, o?.metadata);
      state.puts.push(k);
      if (b.length >= 262144) sample(`kv.put ${k}`);
      stored(k);
    },
    async list({ prefix }) { return { keys: [...kv.keys()].filter((k) => k.startsWith(prefix)).map((name) => ({ name, metadata: meta.get(name) })), list_complete: true }; },
    async delete(k) { kv.delete(k); },
  };
  const caches = { default: {
    async match(r) { const b = colo.get(typeof r === "string" ? r : r.url); return b === undefined ? undefined : new Response(b); },
    async put(r, res) { act(`cache.put ${new URL(r.url).pathname}`); const b = Buffer.from(await res.arrayBuffer()); keep(colo, r.url, b); if (b.length >= 262144) sample(`cache.put ${new URL(r.url).pathname}`); },
    async delete(r) { return colo.delete(r.url); },
  } };
  const fetchDb = async (_url, init) => {
    const { p_fn, p_args } = JSON.parse(init.body), key = `${p_fn}?${JSON.stringify(p_args ?? {})}`, how = act(`db ${p_fn}`);
    const b = db.get(key);
    if (how === 503 || b === undefined) return new Response("unavailable", { status: 503 });
    if (b.length >= 262144) sample(`db ${p_fn}`);
    return new Response(pieces(b, how), { status: how === 206 ? 206 : 200, headers: { "Content-Type": "application/json", ...(how ? {} : { "Content-Length": String(b.length) }) } });
  };
  const digest = (pred = () => true) => Object.fromEntries([...kv].filter(([k]) => pred(k)).sort(([a], [b]) => (a < b ? -1 : 1)).map(([k, b]) => [k, `${b.length}:${crypto.createHash("sha256").update(b).digest("hex")}`]));
  return { kv, colo, db, state, sample, digest, env: { DESK_KV, LIVE_COPY: "1", PROFILE_COPIES: "1", PROFILE_SLICES_LATE: "1", SPLIT_CLOSE: "0", ...vars }, caches, fetchDb };
}
/** This process's Workers runtime, from now on: the world's stores, its clock, its variables. What the code logs as objects is kept in state.logs. */
export function installWorld(w) {
  globalThis.__pending = [];
  globalThis.__env = w.env;
  globalThis.caches = w.caches;
  globalThis.fetch = w.fetchDb;
  Date.now = () => w.state.now;
  Math.random = () => 0.5;
  process.env.NEXT_PUBLIC_RANKINGS = "1";
  process.env.SUPABASE_URL = "https://db.test";
  process.env.SUPABASE_PUBLISHABLE_KEY = "k";
  process.env.OMA_DB_SECRET = "s";
  const keepLog = (x) => { if (x && typeof x === "object" && typeof x.event === "string") w.state.logs.push(x); w.logged?.(x); };
  console.log = keepLog; console.info = keepLog; console.error = keepLog;
}
export const settle = async () => { while (globalThis.__pending.length) await Promise.allSettled(globalThis.__pending.splice(0)); };
/** The keys whose bytes the tests compare: everything but the ledger itself. */
export const written = (k) => !k.startsWith("ledger:");

if (process.argv[1] && import.meta.url === new URL(`file://${path.resolve(process.argv[1])}`).href) {
  const [mode, dir, a = "1", b = "1"] = process.argv.slice(2);
  install();
  if (mode === "gen") {
    const made = await generate(Number(a), Number(b));
    save(made, dir);
    process.stdout.write(`${JSON.stringify(made.info)}\n`);
  } else if (mode === "run") {
    const { vars = {}, minute = 1, only = null, measure = true } = JSON.parse(a), data = load(dir);
    const mb = (n) => +(n / 1048576).toFixed(1), STATS = "json1:ledger-merged-stats";
    let w = null;
    const said = (key) => { if (key === STATS) fs.writeSync(1, `${JSON.stringify({ stored: w.digest((k) => k === STATS)[STATS], peakMB: mb(w.state.peak), peakHeapMB: mb(w.state.peakHeap), peakOutsideMB: mb(w.state.peakOutside) })}\n`); };
    w = makeWorld(data, { now: data.info.T1 + 600_000 + minute * 60_000, vars, measure, stored: said });
    installWorld(w);
    const lib = await import("../lib/db.ts");
    w.sample("lib/db.ts loaded");
    const loaded = w.state.peak, t = performance.now();
    let keys = null, error = null;
    try { keys = only === "lean" ? [await lib.leanStatsCopy()] : only === "solved" ? [await lib.leanSolvedCopy()] : await lib.renewLedgerMerges(); await settle(); } catch (e) { error = String(e); }
    fs.writeSync(1, `${JSON.stringify({ keys, error, ms: Math.round(performance.now() - t), loadedMB: mb(loaded), peakMB: mb(w.state.peak), peakHeapMB: mb(w.state.peakHeap), peakOutsideMB: mb(w.state.peakOutside), peakAt: w.state.peakAt,
      puts: w.state.puts.filter(written), logs: w.state.logs.filter((l) => l.event === "lean_stats" || l.event === "lean_solved"), digest: w.digest(written) })}\n`);
  } else throw new Error("gen <dir> [scale] [seed] | run <dir> '<json>'");
}
