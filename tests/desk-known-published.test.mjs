// A known result that was reported solved elsewhere, or that the list of settled problems names, stays on offer with DESK_KNOWN_PUBLISHED=1
// (lib/knownopen.ts), with its source in the answer. Absent or "0", and for every open problem: as before.
// Run: node --experimental-strip-types --no-warnings --test tests/desk-known-published.test.mjs
// The route runs for real on small stubs (as tests/desk-handout-stop.test.mjs); the list is the real one, with lines added for the test.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test, { afterEach, beforeEach } from "node:test";

const LINK = (id) => `https://example.org/${id}`;
// known results: reported, settled, free, doubted, flagged, replaced, with a proof waiting, both reported and settled; and an open one reported
const KNOWN = ["K.reported", "K.settled", "K.free", "K.doubt", "K.flagged", "K.old", "K.waits", "K.both"], OPEN = ["O.reported", "O.settled", "O.free"];
const state = (globalThis.__known = { reports: {}, feed: null, crowd: [] });
const STUBS = {
  "@/lib/physics": `export const physicsProblems = [], physicsProblem = () => null, physicsStatement = () => "";`,
  "@/lib/biology": `export const biologyProblems = [], biologyProblem = () => null, biologyStatement = () => "", biologyStatementNow = async () => "";`,
  "@/lib/biology-challenges": `export const biologyChallenges = [], biologyChallenge = () => null, challengeRefusal = () => null;`,
  "server-only": ``,
  "@/lib/submitenv": `export const submitStore = () => null, submitLive = async () => false, deskFailOpen = () => true, siteHoldLong = () => "off", deskLineage = () => "off", forceSkipsOnMain = () => false, deskLeaseExclusive = () => "off";`,
  "@/lib/edgecache": `export const cachedJSON = async (key, ttl, f) => f(); export const inBackground = (p) => { p?.catch?.(() => {}); };`,
  "@/lib/submitcore": `export const EARLIEST_TTL = 20, deskHoldsCacheKey = async () => "k", deskHoldsView = async () => ({ holds: {} });`,
  "@/lib/acceptholds": `export const acceptHolds = async () => false;`,
  "@/lib/biology-openprs": `export const getOpenPrs = async () => new Map();`,
  "@/lib/flags": `export const BIOLOGY_ENABLED = false, PHYSICS_ENABLED = false, CS_ENABLED = false, CHEMISTRY_ENABLED = false;`,
  "@/lib/outcome": `export const statementUnderReview = (id) => id === "K.flagged", outcomeOf = (k, id) => (id === "K.flagged" ? "misstated" : "pending");`,
  "@/lib/withdrawn": `export const withdrawnFrom = () => null;`,
  "@/lib/statement-corrections": `export const statementCorrections = { superseded: (id) => id.startsWith("K.old") && !id.startsWith("K.old-c2"), newest: () => "K.old-c2" };`,
  // (the rule of lib/catalog.ts, which the real catalogue's own test below reads in its source)
  "@/lib/catalog": `
    import { setKnown } from "@/lib/knownopen";
    const P = (id, kind) => ({ id, decl: id, title: id, source: "test", kind, difficulty: 30, fields: [], fame: 1 });
    export const PROBLEMS = [...${JSON.stringify(KNOWN)}.map((id) => P(id, "known")), ...${JSON.stringify(OPEN)}.map((id) => P(id, "open"))];
    export const getProblem = (id) => PROBLEMS.find((p) => p.id === id);
    setKnown((id) => getProblem(id)?.kind === "known" && !["K.flagged", "K.old"].includes(id));
    export const getFull = async (id) => ({ ...getProblem(id), statement: "", lean: "", module: "", file: "", line: 0, ref: "" });
    export const skeleton = () => "", proofPath = (p) => "proofs/" + p.id + ".lean", statementSkeleton = () => "";`,
  "@/data/elsewhere_cleared.json": `export default { entries: {} };`,
  "@/lib/db": `
    const step = (parent) => ({ id: parent + ".R1.H1", parent, reduction: parent + ".R1", k: 1, statement: "True", module: "", points: 5,
      created_at: "", solved: false, reduction_pr: "#1", reduction_by: "x" });
    export const addNote = async () => {}, touchProblem = async () => {}, getBioExisting = async () => new Set(),
      getBioPending = async () => new Map(), deskOnlineFor = () => true;
    export const deskOnline = true, deskDown = () => false, hashIp = () => "h";
    export const getElsewhereReports = async () => globalThis.__known.reports, getLiveMap = async () => new Map(globalThis.__known.crowd);
    export const getStats = async () => ({ solved: [] });
    export const getSteps = async (id) => ["K.reported", "K.settled", "O.reported", "O.settled"].map(step).filter((s) => !id || s.id === id);
    export const getStepRows = async () => getSteps(), getNoRepeat = async () => null;`,
  "@/lib/team": `export const getFeed = async () => globalThis.__known.feed, claimTeam = async () => ({ lease: "00000000-0000-0000-0000-000000000001", boardOn: false }), deadEnds = async () => [];`,
  "@/lib/desk": `export const bioLimit = async () => null, json = (b, status = 200) => new Response(JSON.stringify(b), { status }), clientIp = () => "1.1.1.1", guarded = (h) => h;`,
  "@/lib/site": `export const SITE = "https://example.invalid", REPO = "example/test";`,
  "@/lib/collab": `export const teamFields = () => ({});`,
  "@/content/event.json": `export default { title: "ended", start: "2000-01-01T00:00:00Z", end: "2000-01-02T00:00:00Z", problems: [] };`,
  "@/lib/event": `export const guideFor = () => null, inEvent = () => false, isEventStep = () => false, valueOnly = () => false, routeAll = false;`,
  "@/lib/pendingprs": `export const getPending = async () => new Map([["K.waits", { pr: 1 }]]), pendingCapped = () => new Set(), pendingError = (id) => ({ error: "proof_pending", id }), pendingStale = () => new Map();`,
  "@/lib/deskoffline": `export const countHandout = async () => {}, dbDown = () => false, DEGRADED_NEXT = {}, offlineLease = () => "x", offlineScores = async (m) => m;`,
  "@/lib/submissions": `export const getPrList = async () => ({ at: new Date().toISOString(), prs: [], queue: {} });`,
};
registerHooks({
  resolve(specifier, context, next) {
    if (Object.hasOwn(STUBS, specifier)) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const result = next(new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context.parentURL?.startsWith("stub:") ? { ...context, parentURL: import.meta.url } : context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { source: STUBS[url.slice(5)], format: "module", shortCircuit: true };
    return next(url, context);
  },
});
const { GET } = await import("../app/api/desk/next/route.ts");
const { handoutStop, STOPPED } = await import("../lib/handoutstop.ts");
const { KNOWN_NOTE, KNOWN_STEP_NOTE, publishedAt, publishedField, toFormalize } = await import("../lib/knownopen.ts");

const ask = async (q) => { const r = await GET(new Request(`https://example.invalid/api/desk/next?handle=agent-1&${q}`)); return { status: r.status, body: await r.json() }; };
const draws = async (q, n = 60) => { const seen = new Set(); for (let i = 0; i < n; i++) seen.add((await ask(q)).body.problem?.id); return [...seen].sort(); };
beforeEach(() => {
  delete process.env.DESK_KNOWN_PUBLISHED;
  state.crowd = [];
  state.feed = { team: [], notes: [], boardOn: true };
  state.reports = Object.fromEntries(["K.reported", "K.both", "K.doubt", "K.flagged", "K.old", "K.waits", "O.reported", "K.reported.R1.H1", "O.reported.R1.H1"].map((id) => [id, { url: LINK(id), at: "2026-12-01T00:00:00Z" }]));
  for (const id of ["K.settled", "K.both", "O.settled"]) STOPPED.set(id, { kind: "settled", date: "2026-12-04", sources: [LINK(`list-${id}`)] });
  STOPPED.set("K.doubt", { kind: "doubt", sources: [LINK("doubt")] });
});
afterEach(() => { for (const id of ["K.settled", "K.both", "O.settled", "K.doubt"]) STOPPED.delete(id); delete process.env.DESK_KNOWN_PUBLISHED; });

test("off (absent, 0, or any other value): a report and a line of the list stop a known result, by name and in the draws, and no field is added", async () => {
  for (const v of [undefined, "0", "", "true", "on"]) {
    if (v === undefined) delete process.env.DESK_KNOWN_PUBLISHED; else process.env.DESK_KNOWN_PUBLISHED = v;
    assert.deepEqual(await draws("kind=known&level=solid"), ["K.free"]);
    for (const [id, error, url] of [["K.reported", "reported_solved_elsewhere", LINK("K.reported")], ["K.settled", "not_handed_out", LINK("list-K.settled")], ["K.both", "not_handed_out", LINK("list-K.both")],
      ["K.reported.R1.H1", "reported_solved_elsewhere", LINK("K.reported.R1.H1")], ["K.settled.R1.H1", "not_handed_out", LINK("list-K.settled")]]) {
      const r = await ask(`problem=${id}`);
      assert.deepEqual([r.status, r.body.error, r.body.url], [409, error, url], `${id} ${v}`);
    }
    const free = await ask("problem=K.free");
    assert.equal(free.status, 200); assert.ok(!("published" in free.body));
    assert.ok(!("published" in (await ask("problem=K.reported&force=1")).body));
  }
});

test("on: they are drawn and leased by name, with the source, the order to credit the authors, and the rule on imports", async () => {
  process.env.DESK_KNOWN_PUBLISHED = "1";
  assert.deepEqual(await draws("kind=known&level=solid", 120), ["K.both", "K.free", "K.reported", "K.settled"]);
  for (const [id, sources] of [["K.reported", [LINK("K.reported")]], ["K.settled", [LINK("list-K.settled")]], ["K.both", [LINK("list-K.both"), LINK("K.both")]],
    ["K.reported.R1.H1", [LINK("K.reported.R1.H1"), LINK("K.reported")]], ["K.settled.R1.H1", [LINK("list-K.settled")]]]) {
    const r = await ask(`problem=${id}`);
    assert.equal(r.status, 200, id); assert.ok(r.body.lease, id);
    assert.deepEqual(r.body.published, { sources, note: id.includes(".R") ? KNOWN_STEP_NOTE : KNOWN_NOTE }, id);
  }
  assert.match(KNOWN_NOTE, /Credit the original authors/); assert.match(KNOWN_NOTE, /cannot be imported/); assert.match(KNOWN_NOTE, /has not been checked/);
  const free = await ask("problem=K.free");   // (nothing on record: nothing said)
  assert.equal(free.status, 200); assert.ok(!("published" in free.body));
  assert.ok((await draws("kind=step")).includes("K.settled.R1.H1"));
});

test("on: a result that its source refutes stays off, with its steps, and only web links are given", async () => {
  process.env.DESK_KNOWN_PUBLISHED = "1";
  STOPPED.set("K.settled", { kind: "settled", refutes: true, date: "2026-12-04", sources: [LINK("list-K.settled")] });
  for (const id of ["K.settled", "K.settled.R1.H1"]) { const r = await ask(`problem=${id}`); assert.deepEqual([r.status, r.body.error], [409, "not_handed_out"], id); }
  assert.ok(!(await draws("kind=known&level=solid", 120)).includes("K.settled"));
  for (const id of ["PoincareConjecture.poincare_conjecture.variants.smooth_dimension_four", "Erdos212.erdos_212", "wp-green-s-conjecture"]) assert.equal(STOPPED.get(id)?.refutes, true, id);
  assert.deepEqual(publishedField("K.reported", ["javascript:alert(1)", 5, undefined, LINK("a")]), { published: { sources: [LINK("a")], note: KNOWN_NOTE } });
  assert.deepEqual(publishedField("K.reported", ["ftp://example.invalid/a"]), {});
});

test("on: a flagged, doubted or replaced statement and one with a proof waiting stay off", async () => {
  process.env.DESK_KNOWN_PUBLISHED = "1";
  for (const [id, error] of [["K.doubt", "not_handed_out"], ["K.flagged", "statement_under_review"], ["K.old", "statement_corrected"], ["K.waits", "proof_pending"]]) {
    const r = await ask(`problem=${id}`);
    assert.deepEqual([r.status, r.body.error], [409, error], id);
  }
  state.feed = null;   // (the team unread: the replaced one is still refused, by its report)
  assert.equal((await ask("problem=K.old")).body.error, "reported_solved_elsewhere");
});

test("on: an open problem that was reported or settled elsewhere stays off, with its steps, as before", async () => {
  process.env.DESK_KNOWN_PUBLISHED = "1";
  assert.deepEqual(await draws("kind=open"), ["O.free"]);
  for (const [id, error] of [["O.reported", "reported_solved_elsewhere"], ["O.settled", "not_handed_out"], ["O.reported.R1.H1", "reported_solved_elsewhere"], ["O.settled.R1.H1", "not_handed_out"]]) {
    const r = await ask(`problem=${id}`);
    assert.deepEqual([r.status, r.body.error], [409, error], id); assert.ok(!("published" in r.body));
    assert.equal(toFormalize(id), false); assert.deepEqual(publishedAt(id), []);
  }
  assert.ok(handoutStop("O.settled")); assert.equal(handoutStop("K.settled"), null);
});

test("on: a request that names nothing gets one of them only while nobody is on it, then goes on among every kind", async () => {
  process.env.DESK_KNOWN_PUBLISHED = "1";
  for (const q of ["", "kind=known"]) {
    state.crowd = [["K.reported", 1], ["K.free", 3]];
    assert.ok(!(await draws(q, 120)).includes("K.reported"), q);
    state.crowd = [["K.reported", 1], ["K.both", 1], ["K.settled", 1]];
    assert.deepEqual(await draws(q), ["K.free"], q);
    state.reports["K.free"] = { url: LINK("K.free"), at: "2026-12-01T00:00:00Z" }; state.crowd.push(["K.free", 1]);
    assert.ok((await draws("kind=known&level=solid")).includes("K.reported"), "asked for with a level: drawn beside another agent");
    const r = await ask(q);
    assert.equal(r.status, 200); assert.equal(r.body.fallback?.from ?? r.body.problem.kind, "known");
    assert.ok((await draws(q)).includes("O.free"), q);
    delete state.reports["K.free"];
  }
});

test("no points, credit, intake, verdict, splitting or merging code reads the switch; the site sets it", () => {
  const src = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");
  for (const f of ["lib/points.ts", "lib/ledgercore.ts", "lib/splitrules.ts", "lib/outcome.ts", "lib/splitclose.ts", "lib/verdictcaller.ts", "app/api/verdict/route.ts"]) assert.doesNotMatch(src(f), /knownopen|DESK_KNOWN_PUBLISHED/, f);
  assert.match(src("cloudflare.config.ts"), /^      DESK_KNOWN_PUBLISHED: bindings\.text\("[01]"\),$/m);
  assert.match(src("lib/catalog.ts"), /setKnown\(\(id\) => BY_ID\.get\(id\)\?\.kind === "known" && outcomeOf\("open", id\) !== "misstated" && !editions\.superseded\(id\)\)/);
});
