// What a page's render waits for (2 Jan 2027): reads that do not need one another are asked for together, and the answers stay the same.
// Run with: node --experimental-strip-types --test tests/render-waits.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";

const T = (globalThis.__waits = { asked: [], gate: null, failStats: false, later: [] });
const P = [["zeta-a", "Zeros of the zeta function", 90], ["zeta-b", "Another zeta question", 10], ["knot-a", "A question about knots", 20]]
  .map(([id, title, fame]) => ({ id, title, source: "arXiv", kind: "open", fields: ["Number Theory"], level: 30, fame, erdos: null, difficulty: 30, tags: [] }));
T.P = P;
const STUBS = {
  "server-only": "export {};",
  "@/lib/edgecache": "const T = globalThis.__waits; export const cachedJSON = async (k, t, f) => f(); export const joinFlight = () => null; export const inBackground = (p) => { T.later.push(p.catch(() => {})); };",
  "@/lib/d1": "const T = globalThis.__waits; export const catalogMatch = async (q) => { T.asked.push('index'); return { ids: T.P.filter((p) => /zeta/i.test(p.title)).map((p) => p.id), full: false }; };",
  "@/lib/db": "const T = globalThis.__waits; export const getLiveMap = async () => new Map(), statsAsOf = () => null; export const getStatsKept = async () => { T.asked.push('stats'); await T.gate; if (T.failStats) throw new Error('stats'); T.asked.push('stats read'); return { solved: [] }; };",
  "@/lib/reported": "export const reportedIds = async () => ['zeta-b'];",
  "@/lib/onmainset": "const T = globalThis.__waits; export const proofsOnMainSoon = async () => { T.asked.push('main'); return new Set(); }; export const solvedWithMain = async (s) => { await proofsOnMainSoon(); return s; };",
  "@/lib/withdrawn": "export const withdrawnFrom = () => null;", "@/lib/handoutstop": "export const handoutStop = () => null, stopOfStatement = () => false;", "@/lib/knownopen": "export const toFormalize = () => false;",
  "@/lib/taken-core": "export const twinOf = () => undefined;", "@/lib/easiest": "export const easiestHonest = () => false, staleForEasiest = async () => null;",
  "@/lib/outcome": "export const outcomeOf = () => 'pending', shownSolved = () => false, statementUnderReview = () => false;",
  "@/lib/catalog": `const P = globalThis.__waits.P; export const PROBLEMS = P, META = { upstreamCommit: "test", total: P.length }, FIELDS = ["Number Theory"], SOURCES = ["arXiv"]; export const getProblem = (id) => P.find((p) => p.id === id), resolveId = () => null, inOrder = () => P;
    export const withExcerpts = async (ps) => ps.map((p) => ({ id: p.id, title: p.title }));`,
};
registerHooks({
  resolve(s, c, next) {
    if (s in STUBS) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
    return s.startsWith("@/lib/") ? next(new URL(`../${s.slice(2)}.ts`, import.meta.url).href, c) : next(s, c);
  },
  load: (u, c, next) => (u.startsWith("stub:") ? { source: STUBS[u.slice(5)], format: "module", shortCircuit: true } : next(u, c)),
});
const { answer } = await import("../lib/find.ts");
const { filtersOf } = await import("../lib/searchwords.ts");
const { tokenStore } = await import("../lib/tokenusage.ts");
const asked = (qs) => { const sp = new URLSearchParams(qs); return filtersOf((k) => sp.get(k), { fields: ["Number Theory"], sources: ["arXiv"] }); };
const src = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");

test("a search asks the index with its lists, not after them", async () => {
  let open;
  T.gate = new Promise((r) => { open = r; });
  const a = answer(asked("q=zeta"));
  await new Promise((r) => setTimeout(r, 20));
  assert.ok(T.asked.includes("index") && !T.asked.includes("stats read"), T.asked.join(", "));
  open();
  const got = await a;
  assert.deepEqual(got.items.map((x) => [x.id, x.state]), [["zeta-a", "open"], ["zeta-b", "reported"]]);
  assert.equal(T.asked.filter((x) => x === "index").length, 2, "the titles, then the statements: once each");
});

test("no words: the index is not asked; a list that fails leaves no read unhandled", async () => {
  T.gate = null; T.asked = [];
  assert.equal((await answer(asked(""))).total, 3);
  assert.ok(!T.asked.includes("index"));
  T.failStats = true; T.later = [];
  await assert.rejects(answer(asked("q=zeta")), /stats/);
  assert.equal(T.later.length, 1, "the early read is finished behind the answer");
  await Promise.all(T.later);
  T.failStats = false;
});

const credit = { handle: "Someone", ref: "https://example.org/pull/1", model: "model-a" };
const store = (db, seen) => tokenStore({ prepare(sql) {
  seen.push(sql.slice(0, 6));
  const s = db.prepare(sql);
  return { run: async () => s.run(), bind: (...v) => ({ run: async () => ({ meta: s.run(...v) }), all: async () => ({ results: s.all(...v) }) }) };
} });

test("a solved problem's token count is one read; the table is made only when it is missing", async () => {
  const db = new DatabaseSync(":memory:"), first = [], next = [];
  assert.equal(await store(db, first).one("a", credit), null);
  assert.deepEqual(first, ["SELECT", "CREATE", "SELECT"]);
  db.prepare("INSERT INTO public_tokens_v1 VALUES ('a', 'someone', ?, 'model-a', 5, 6, 1)").run(credit.ref);
  const got = await store(db, next).one("a", credit);
  assert.equal(got.input + got.output, 11);
  assert.deepEqual(next, ["SELECT"]);
});

test("another database error is not taken for a missing table", async () => {
  const seen = [], broken = tokenStore({ prepare: (sql) => { seen.push(sql.slice(0, 6)); return { run: async () => ({}), bind: () => ({ all: async () => { throw new Error("D1_ERROR: overloaded"); } }) }; } });
  await assert.rejects(broken.one("a", credit), /overloaded/);
  assert.deepEqual(seen, ["SELECT"]);
});

test("the problem page asks for main's index and the reports beside its other reads, and finishes them behind the answer", () => {
  const page = src("app/p/[id]/page.tsx");
  const at = (s) => { const i = page.indexOf(s); assert.ok(i > 0, s); return i; };
  assert.ok(at("const openSoon = near ?") < at("const [live, records, solvedAll, found] = near"));
  assert.ok(at("const idle = active?.then") < page.lastIndexOf("const p = await getFullOnce(id);"));
  assert.match(page, /solutionsById\(rows\)\.get\(id\) \? null : openReads\(\)/, "nothing more is read for a solved problem");
  assert.match(page, /const early = <T,>\(read: Promise<T>\): Promise<T> => \{ inBackground\(read, "problem page"\); return read; \};/);
  assert.match(page, /const onMain = !solution && !blocked \? await \(openSoon \?\? provedOnMain\(id\)\) : null;/);
  assert.match(page, /if \(onMain === undefined\) unstable_noStore\(\);/, "an index not read is still no page to keep");
});

test("the solved lists judge each row once", () => {
  const page = src("app/solved/page.tsx");
  assert.equal(page.match(/outcomeOf\(/g).length, 1);
  assert.doesNotMatch(page, /\.filter\([^\n]*outcomeOf/);
});
