// DESK_TEAM_SHARE (lib/teamup.ts, 1 Jan 2027): off by default; on, a share of the steps the desk chooses itself goes first to an
// open sibling of a step being worked on, never to a step with a live lease, in the same draw and the same reads. The rules
// alone first, then the route for real on small stubs (EXAMPLE ids).
// Run: node --experimental-strip-types --no-warnings --test tests/teamup.test.mjs   (Node 22.15+)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

const A = "Fine.fine_1", B = "Fine.fine_2", U = "Fine.fine_u1", U2 = "Fine.fine_u2";
const state = { solved: [], onMain: [] };
globalThis.__deskStub = state;

const STUBS = {
  // the site's index of main (lib/mainindex.ts): the files a test puts in onMain; null (no usable index) when onMain is null
  "@/lib/mainindex": `export const freshMainSnapshot = async (store, paths) => { globalThis.__deskStub.reads = (globalThis.__deskStub.reads ?? 0) + 1; (globalThis.__deskStub.readPaths ??= []).push(...paths);
    return globalThis.__deskStub.onMain === null ? null : { files: new Set(paths.filter((p) => globalThis.__deskStub.onMain.includes(p))) }; };`,
  "@/lib/physics": `export const physicsProblems = [], physicsProblem = () => null, physicsStatement = () => "";`,
  "@/lib/biology": `export const biologyProblems = [], biologyProblem = () => null, biologyStatement = () => "", biologyStatementNow = async () => "";`,
  "@/lib/biology-challenges": `export const biologyChallenges = [], biologyChallenge = () => null, challengeRefusal = () => null;`,
  "server-only": ``,
  "@/lib/submitenv": `export const submitStore = () => null, submitLive = async () => false, deskFailOpen = () => globalThis.__deskFailOpen === true, siteHoldLong = () => "off", deskLineage = () => globalThis.__deskLineage ?? "off", forceSkipsOnMain = () => globalThis.__forceSkipsOnMain === true, deskLeaseExclusive = () => globalThis.__deskLeaseExclusive ?? "off";`,
  // the site's queue (app/api/desk/next siteHeld): no store here, so never read (tests/desk-site-held.test.mjs reads it)
  "@/lib/edgecache": `export const cachedJSON = async (key, ttl, f) => f(); export const inBackground = (p) => { p?.catch?.(() => {}); };`,
  "@/lib/submitcore": `export const EARLIEST_TTL = 20, deskHoldsCacheKey = async () => "k", deskHoldsView = async () => ({ holds: {} });`,
  "@/lib/acceptholds": `export const acceptHolds = async () => false;`,
  "@/lib/biology-openprs": `export const getOpenPrs = async () => new Map();`,
  "@/lib/flags": `export const BIOLOGY_ENABLED = false, PHYSICS_ENABLED = false, CS_ENABLED = false, CHEMISTRY_ENABLED = false;`,
  "@/lib/catalog": `
    const P = (id, kind = "open") => ({ id, decl: id, title: id, kind, source: "test", difficulty: 30, fields: [], fame: 1 });
    export const PROBLEMS = [P(${JSON.stringify(A)}), P(${JSON.stringify(B)}), P(${JSON.stringify(U)}, "unformalized"), P(${JSON.stringify(U2)}, "unformalized")];
    export const getProblem = (id) => PROBLEMS.find((p) => p.id === id);
    export const getFull = async (id) => ({ ...getProblem(id), statement: "", lean: "", module: "", file: "", line: 0, ref: "" });
    export const skeleton = () => "", proofPath = (p) => "proofs/" + p.id + ".lean", statementSkeleton = () => "";`,
  "@/data/elsewhere_cleared.json": `export default { entries: {} };`,
  "@/lib/db": `
    import { expandStepRow } from "@/lib/steps";
    export const addNote = async () => {}, touchProblem = async () => {}, getBioExisting = async () => new Set(),
      getBioPending = async () => new Map(), deskOnlineFor = () => true;
    export const deskOnline = true, deskDown = () => globalThis.__deskStub.down === true, hashIp = () => "h";
    export const getElsewhereReports = async () => ({}), getLiveMap = async () => globalThis.__deskStub.live ?? new Map();
    // lib/norepeat.ts: what the handle released lately and the stale problems (null: none, the choice as before)
    export const getNoRepeat = async (handle) => { const n = globalThis.__deskStub.norepeat; globalThis.__deskStub.norepeatAsked = [...(globalThis.__deskStub.norepeatAsked ?? []), handle];
      return n ? { released: new Set(n.released ?? []), stale: new Set(n.stale ?? []) } : null; };
    export const getStats = async () => ({ solved: globalThis.__deskStub.solved });
    export const getSteps = async (id) => globalThis.__deskStub.rows.filter((r) => !id || r[0] === id).map(expandStepRow);
    export const getStepRows = async () => globalThis.__deskStub.rows;`,
  "@/lib/team": `export const getFeed = async (id) => { globalThis.__deskStub.feedReads = (globalThis.__deskStub.feedReads ?? 0) + 1; if (globalThis.__deskStub.feedDown) throw new Error("down"); if (globalThis.__deskStub.feedHang) return new Promise(() => {}); return { team: (globalThis.__deskStub.team ?? {})[id] ?? [], notes: [] }; }, claimTeam = async (id) => { (globalThis.__deskStub.claimed ??= []).push(id); return { lease: "00000000-0000-0000-0000-000000000001", boardOn: false, team: (globalThis.__deskStub.claimTeam ?? {})[id] ?? [] }; }, deadEnds = async () => [];`,
  "@/lib/desk": `export const bioLimit = async () => null, json = (b, status = 200) => new Response(JSON.stringify(b), { status }), clientIp = () => "1.1.1.1", guarded = (h) => h;`,
  "@/lib/points": `export const points = () => 10, quotePoints = points, csPoints = () => 65, utilityOf = () => 1;`,
  "@/lib/site": `export const SITE = "https://example.invalid", REPO = "example/test";`,
  "@/lib/collab": `export const teamFields = () => ({});`,
  "@/content/event.json": `export default { title: "ended", start: "2000-01-01T00:00:00Z", end: "2000-01-02T00:00:00Z", problems: [] };`,
  "@/lib/event": `export const guideFor = () => null, inEvent = () => false, isEventStep = () => false, valueOnly = () => false, routeAll = false;`,
  "@/lib/pendingprs": `export const getPending = async () => new Map(), pendingCapped = () => new Set(), pendingError = (id) => ({ error: "proof_pending", id }), pendingStale = () => globalThis.__pendingStale ?? new Map();`,
  "@/lib/deskoffline": `export const countHandout = async () => {}, dbDown = () => false, DEGRADED_NEXT = {}, offlineLease = () => "x", offlineScores = async (m) => m;`,
  // the merger's list of open pull requests (the caps): an empty fresh one unless a test sets prList
  "@/lib/submissions": `export const getPrList = async () => globalThis.__deskStub.prList === undefined
    ? { at: new Date().toISOString(), prs: [], queue: {} } : globalThis.__deskStub.prList;`,
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const result = next(new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { source: STUBS[url.slice(5)], format: "module", shortCircuit: true };
    return next(url, context);
  },
});

const { forgetOnMain } = await import("../lib/deskonmain.ts");
const { GET } = await import("../app/api/desk/next/route.ts");
const ask = async (q) => {
  const r = await GET(new Request(`https://example.invalid/api/desk/next?handle=agent-1&${q}`));
  return { status: r.status, body: await r.json() };
};
const reset = (onMain) => { forgetOnMain(); state.onMain = onMain; state.reads = 0; };

const { firstThen, joinsTeam, liveSiblings, sameSplit, splitOf, TEAM_PER_STEP, teamShare, teamSteps } = await import("../lib/teamup.ts");
const row = (id, solved = 0, points = 5) => [id, points, solved, "x", "2026-12-01T00:00:00Z", "g:1#*"];
const ids = (l) => l.map((x) => x.id).sort();

test("the share: a whole percent, never above 50; anything else is off", () => {
  for (const [v, want] of [["25", 0.25], [" 5 ", 0.05], ["50", 0.5], ["80", 0.5], ["0", 0], ["", 0], [undefined, 0], ["on", 0], ["-5", 0], ["2.5", 0], ["100", 0], ["1e1", 0], [25, 0]]) {
    assert.equal(teamShare(v === undefined ? null : v), want, String(v));
  }
  delete process.env.DESK_TEAM_SHARE;
  assert.equal(teamShare(), 0);
});

test("the reduction of a step, and its live siblings", () => {
  assert.equal(splitOf("X.R1.H2"), "X.R1");
  assert.equal(splitOf("X.R1.H2.R12.H4"), "X.R1.H2.R12");
  for (const id of ["X", "X.R1", "X.R1.H5", "X.R1.H2.variant"]) assert.equal(splitOf(id), null);
  const live = new Map([["X.R1.H1", 1], ["X.R1.H3", 2], ["X.R2.H4", 1], ["X", 3]]);
  assert.deepEqual(liveSiblings("X.R1.H2", live), ["X.R1.H1", "X.R1.H3"]);
  assert.deepEqual(liveSiblings("X.R1.H1", live), ["X.R1.H3"]);
  assert.deepEqual(liveSiblings("X.R2.H4", live), []);
  assert.deepEqual(liveSiblings("X", live), []);
});

test("who is on offer: open siblings of a live step, not live, not split, not ranked down; no cousin, no step of a live problem", () => {
  const all = ["X.R1.H1", "X.R1.H2", "X.R1.H3", "X.R1.H4", "X.R2.H1", "X.R1.H3.R1.H1", "Y.R1.H1", "Y.R1.H2", "Z.R1.H1", "Z.R1.H2"].map((id) => row(id));
  const open = all.map((r) => ({ id: r[0] }));
  const live = new Map([["X.R1.H1", 1], ["Y", 1], ["Z.R1.H1", 1], ["Z.R1.H2", 1]]);
  // (X.R1.H3 is split; X.R2 is another way to prove X; a proof of Y itself would make its steps useless; all of Z.R1 is taken)
  assert.deepEqual(ids(teamSteps(all, open, live)), ["X.R1.H2", "X.R1.H4"]);
  assert.deepEqual(ids(teamSteps(all, open, live, (id) => (id === "X.R1.H2" ? 2 : 0))), ["X.R1.H4"]);
  assert.deepEqual(ids(teamSteps(all, open.filter((x) => x.id !== "X.R1.H4"), live)), ["X.R1.H2"], "only what the desk could hand out");
  assert.deepEqual(teamSteps(all, open, new Map()), []);
  assert.deepEqual(teamSteps(all, open, new Map([["X.R1.H1", 0]])), []);
  assert.deepEqual(ids(teamSteps(all.map((r) => ({ id: r[0] })), open, live)), ["X.R1.H2", "X.R1.H4"], "whole steps in the list too");
});

test("few steps to join: fewer draws go there", () => {
  assert.equal(joinsTeam(0, 0.5, 0), false);
  assert.equal(joinsTeam(TEAM_PER_STEP * 2 - 0.001, 0.5, 2), true);
  assert.equal(joinsTeam(TEAM_PER_STEP * 2, 0.5, 2), false);
  assert.equal(joinsTeam(0.24, 0.25, 1000), true);
  assert.equal(joinsTeam(0.25, 0.25, 1000), false);
  assert.equal(joinsTeam(0, 0, 1000), false);
});

test("two draws as one: the first to its end, then the other", () => {
  const from = (l) => (skip) => l.find((x) => !skip.has(x)) ?? null;
  const d = firstThen(from(["a"]), from(["a", "b"])), skip = new Set();
  assert.equal(d(skip), "a"); skip.add("a");
  assert.equal(d(skip), "b"); skip.add("b");
  assert.equal(d(skip), null);
});

test("the note: the steps, where their notes are, no handle; nothing when nobody is beside", () => {
  const s = sameSplit("X.R1.H2", new Map([["X.R1.H1", 1]]), "https://e.invalid");
  assert.deepEqual([s.reduction, s.steps, s.notes], ["X.R1", ["X.R1.H1"], ["https://e.invalid/api/desk/board?problem=X.R1.H1"]]);
  assert.match(s.note, /^X\.R1\.H1 of the same split is being worked on now/);
  assert.equal(sameSplit("X.R1.H2", new Map([["X.R1.H2", 1]]), ""), null);
});

// --- the route ---------------------------------------------------------------------------------------------------------
const logs = [], realLog = console.log;
console.log = (x, ...rest) => { if (x?.event === "desk_team_draw") logs.push(x); else realLog(x, ...rest); };
const realRandom = Math.random;
test.after(() => { console.log = realLog; Math.random = realRandom; delete process.env.DESK_TEAM_SHARE; });
const mate = `${A}.R1.H1`, beside = `${A}.R1.H2`;
// 300 free steps of B's problem worth far more, against one open step beside a live one
const many = Array.from({ length: 300 }, (_, i) => row(`${B}.R${1 + Math.floor(i / 4) % 99}.H${1 + (i % 4)}`, 0, 50));
const liveMap = (ids, age = 0) => Object.assign(new Map(ids.map((id) => [id, 1])), { at: Date.now() - age });
/** share: the variable. dice: the request's own first number (the team's); the draws after it are really random. */
const setup = (share, dice, rows = [row(mate), row(beside), ...many]) => {
  reset([]);
  if (share === undefined) delete process.env.DESK_TEAM_SHARE; else process.env.DESK_TEAM_SHARE = share;
  let first = true;
  Math.random = () => (first ? (first = false, dice) : realRandom());
  Object.assign(state, { rows, live: liveMap([mate]), down: false, solved: [], norepeat: undefined, claimed: [], claimTeam: {}, team: {} });
  globalThis.__deskLeaseExclusive = undefined;
  logs.length = 0;
};

test("on: a step drawn by kind goes beside the live one; the answer says so; one read of main, as before", async () => {
  setup("50", 0);
  const r = await ask("kind=step");
  assert.equal(r.status, 200, JSON.stringify(r.body));
  assert.equal(r.body.problem.id, beside);
  assert.deepEqual(r.body.sameSplit.steps, [mate]);
  assert.equal(r.body.suggest.action, "team");
  assert.match(r.body.suggest.text, new RegExp(`tools/oma\\.sh board ${mate.replaceAll(".", "\\.")}$`));
  assert.equal(state.reads, 1);
  assert.deepEqual(logs, [{ event: "desk_team_draw", id: beside, steps: 1 }]);
});

test("off (0, absent, not a number) or outside the share: the usual draw, and off the answer has no new field", async () => {
  for (const [share, dice] of [["0", 0], [undefined, 0], ["yes", 0], ["50", 0.6], ["50", 0.03]]) {
    setup(share, dice, [row(mate), row(beside, 0, 1), ...many.map((r) => [r[0], 1e9, ...r.slice(2)])]);
    const r = await ask("kind=step");
    assert.equal(r.status, 200);
    assert.notEqual(r.body.problem.id, beside, `${share} ${dice}`);
    assert.equal(logs.length, 0);
    setup(share, dice);
    const named = await ask(`problem=${beside}`);
    assert.equal("sameSplit" in named.body, share === "50");
    assert.equal("suggest" in named.body, share === "50");
  }
});

test("on: a request that names a field, a level or a source is drawn as before", async () => {
  for (const q of ["kind=step&field=x", "kind=step&level=hard", "kind=step&source=test"]) {
    setup("50", 0, [row(mate), row(beside, 0, 1), ...many.map((r) => [r[0], 1e9, ...r.slice(2)])]);
    assert.notEqual((await ask(q)).body.problem.id, beside, q);
  }
});

test("on: every check of a drawn step stays: on main, solved, disproved, released lately: another step", async () => {
  for (const [what, change] of [
    ["on main", () => { state.onMain = [`proofs/${beside}.lean`]; }],
    ["solved", () => { state.solved = [{ problem_id: beside, polarity: "proof" }]; }],
    ["a sibling disproved", () => { state.solved = [{ problem_id: `${A}.R1.H3`, polarity: "disproof" }]; }],
    ["released lately", () => { state.norepeat = { released: [beside] }; }],
  ]) {
    setup("50", 0);
    change();
    const r = await ask("kind=step");
    assert.equal(r.status, 200, what);
    assert.ok(r.body.problem.id.startsWith(B), `${what}: ${r.body.problem.id}`);
    assert.equal(state.reads, 1, what);
    assert.equal(logs.length, 0);
  }
});

test("on: never a second agent on one statement; with exclusive leases on, the same", async () => {
  for (const mode of ["off", "on"]) {
    setup("50", 0);
    globalThis.__deskLeaseExclusive = mode;
    state.live = liveMap([mate, beside]);
    assert.ok((await ask("kind=step")).body.problem.id.startsWith(B));
    setup("50", 0);
    globalThis.__deskLeaseExclusive = mode;
    assert.equal((await ask("kind=step")).body.problem.id, beside);
  }
});

test("on: a list of live leases over 90 s old or of no known age, or the database down: the usual draw, and nothing said", async () => {
  const dear = [row(mate), row(beside, 0, 1), ...many.map((r) => [r[0], 1e9, ...r.slice(2)])];
  for (const [what, change, joins] of [
    ["80 s", () => { state.live = liveMap([mate], 80_000); }, true],
    ["100 s", () => { state.live = liveMap([mate], 100_000); }, false],
    ["no age", () => { state.live = new Map([[mate, 1]]); }, false],
    ["database down", () => { state.down = true; }, false],
  ]) {
    setup("50", 0, dear);
    change();
    const drawn = await ask("kind=step");
    assert.equal(drawn.status, 200, what);
    assert.equal(drawn.body.problem.id === beside, joins, what);
    const named = await ask(`problem=${beside}`);
    assert.equal(named.status, 200, what);
    assert.deepEqual(["sameSplit" in named.body, "suggest" in named.body], [joins, joins], what);
  }
});
