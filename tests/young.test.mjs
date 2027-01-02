// DESK_YOUNG_SHARE (lib/young.ts, 2 Jan 2027), a trial: in a share of the hours of each handle, the steps the desk chooses itself are looked
// for first among the young steps of steps, in the same draw and the same reads. The rules alone first, then the route for real on
// small stubs (EXAMPLE ids).
// Run: node --experimental-strip-types --no-warnings --test tests/young.test.mjs   (Node 22.15+)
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
const ask = async (q, handle) => {
  const r = await GET(new Request(`https://example.invalid/api/desk/next?handle=${handle}&${q}`));
  return { status: r.status, body: await r.json() };
};
const reset = (onMain) => { forgetOnMain(); state.onMain = onMain; state.reads = 0; };

const { drawsYoung, YOUNG_MS, youngShare, youngSteps, youngTurn } = await import("../lib/young.ts");
const now = Date.now(), ago = (h) => new Date(now - h * 3_600_000).toISOString().replace("Z", "+00:00");
const row = (id, hours = 1, points = 5, solved = 0) => [id, points, solved, "x", ago(hours), "g:1#*"];
const ids = (l) => l.map((x) => x.id).sort(), none = () => false;

test("the share: a whole percent, never above 80; anything else is off", () => {
  for (const [v, want] of [["50", 0.5], [" 5 ", 0.05], ["80", 0.8], ["99", 0.8], ["0", 0], ["", 0], [null, 0], ["on", 0], ["-5", 0], ["2.5", 0], ["100", 0], [50, 0]]) assert.equal(youngShare(v), want, String(v));
  delete process.env.DESK_YOUNG_SHARE;
  assert.equal(youngShare(), 0);
});

test("the turn: the same for a handle in one hour, whatever the case; spread evenly; values that a reader of the feed can check", () => {
  const h = 3_600_000, t = Date.UTC(2027, 0, 2, 11);
  assert.equal(youngTurn("Agent-1", t), youngTurn("agent-1", t + h - 1));
  assert.notEqual(youngTurn("agent-1", t), youngTurn("agent-1", t + h));
  assert.deepEqual([youngTurn("agent-1", t), youngTurn("agent-2", t)].map((x) => x.toFixed(6)), ["0.966381", "0.728684"]);
  for (const list of [Array.from({ length: 10_000 }, (_, i) => youngTurn(`agent-${i}`, t)), Array.from({ length: 10_000 }, (_, i) => youngTurn("agent-1", t + i * h))]) {
    const n = list.filter((x) => x < 0.25).length;
    assert.ok(list.every((x) => x >= 0 && x < 1) && n > 2300 && n < 2700, String(n));
  }
});

test("few steps: fewer draws; none: never", () => {
  assert.equal(drawsYoung(0.24, 0.25, 1000), true);
  assert.equal(drawsYoung(0.25, 0.25, 1000), false);
  assert.equal(drawsYoung(0.03, 0.25, 2), true);
  assert.equal(drawsYoung(0.05, 0.25, 2), false);
  assert.equal(drawsYoung(0, 0.25, 0), false);
  assert.equal(drawsYoung(0, 0, 1000), false);
});

test("who is on offer: young, a step of a step, not split, not the last of its reduction, nobody on it, not ranked down", () => {
  const P = "X.R1.H1.R1", Q = "X.R1.H2";
  const all = [row("X.R1.H1", 2), row(`${P}.H1`), row(`${P}.H2`), row(`${P}.H3`), row(`${P}.H4`), row(`${P}.H4.R1.H1`), row(`${P}.H4.R1.H2`),
    row(Q, 200), row(`${Q}.R1.H1`, 73), row(`${Q}.R1.H2`, 73), row(`${Q}.R2.H1`, 71), row(`${Q}.R2.H2`, 71),
    row(`${Q}.R3.H1`, 1, 5, 1), row(`${Q}.R3.H2`), row(`${Q}.R4.H1`), ["X.R2.H1.R1.H1", 5, 0, "x", null, null]];
  const open = all.filter((r) => !r[2]).map((r) => ({ id: r[0] })), live = new Map([[`${P}.H1`, 1], [`${P}.H2`, 0]]);
  // (R3.H2: its sibling is solved; R4.H1: alone in its reduction)
  const want = [`${P}.H2`, `${P}.H3`, `${P}.H4.R1.H1`, `${P}.H4.R1.H2`, `${Q}.R2.H1`, `${Q}.R2.H2`];
  assert.equal(YOUNG_MS, 72 * 3_600_000);
  assert.deepEqual(ids(youngSteps(all, open, none, live, now)), want);
  assert.deepEqual(ids(youngSteps(all, open, (id) => id === `${Q}.R2.H1`, live, now)), want.slice(0, 4), "a sibling only the solved list knows of");
  assert.deepEqual(ids(youngSteps(all, open, none, live, now, (id) => (id === want[0] ? 2 : 0))), want.slice(1));
  assert.deepEqual(ids(youngSteps(all, open.filter((x) => x.id !== want[1]), none, live, now)), want.filter((x) => x !== want[1]), "only what the desk could hand out");
  assert.deepEqual(ids(youngSteps(all.map((r) => ({ id: r[0], solved: r[2] === 1, created_at: r[4] })), open, none, live, now)), want, "whole steps in the list too");
  assert.deepEqual(youngSteps(all, open, none, live, now + YOUNG_MS * 2), []);
});

// --- the route ---------------------------------------------------------------------------------------------------------
let logs = [];
const realLog = console.log, realRandom = Math.random, realNow = Date.now;
console.log = (x, ...rest) => { if (["desk_team_draw", "desk_step_draw"].includes(x?.event)) logs.push(x); else realLog(x, ...rest); };
Date.now = () => now;   // (one hour for the whole file)
test.after(() => { console.log = realLog; Math.random = realRandom; Date.now = realNow; delete process.env.DESK_TEAM_SHARE; delete process.env.DESK_YOUNG_SHARE; });
// a handle whose turn is under 0.01, one over 0.25 and under 0.5, one over 0.9
const who = (ok) => { for (let i = 0; ; i++) if (ok(youngTurn(`agent-${i}`, now))) return `agent-${i}`; };
const IN = who((x) => x < 0.01), MID = who((x) => x > 0.25 && x < 0.5), OUT = who((x) => x > 0.9);
const young = `${A}.R1.H1.R1.H1`, held = `${A}.R1.H1.R1.H2`;
// 300 old free steps worth far more, against one young step of a step whose sibling is held
const old = Array.from({ length: 300 }, (_, i) => row(`${B}.R${1 + Math.floor(i / 4)}.H${1 + (i % 4)}`, 500, 1e9));
const setup = (share, rows = [row(young), row(held), ...old]) => {
  reset([]);
  if (share === undefined) delete process.env.DESK_YOUNG_SHARE; else process.env.DESK_YOUNG_SHARE = share;
  delete process.env.DESK_TEAM_SHARE;
  Math.random = realRandom;
  Object.assign(state, { rows, live: Object.assign(new Map([[held, 1]]), { at: now }), down: false, solved: [], norepeat: undefined, claimed: [], claimTeam: {}, team: {} });
  logs = [];
};

test("on: the young step for a handle on that side, the usual draw for the others; one read of main, one line in the log each", async () => {
  setup("25");
  const r = await ask("kind=step", IN);
  assert.equal(r.status, 200, JSON.stringify(r.body));
  assert.equal(r.body.problem.id, young);
  assert.equal(r.body.points, 5);
  assert.equal(state.reads, 1);
  assert.deepEqual(logs, [{ event: "desk_step_draw", id: young, from: "young", trial: true }]);
  for (const h of [MID, OUT]) {
    setup("25");
    const u = await ask("kind=step", h);
    assert.ok(u.body.problem.id.startsWith(B), u.body.problem.id);
    assert.equal(state.reads, 1);
    assert.deepEqual(logs, [{ event: "desk_step_draw", id: u.body.problem.id, from: "usual", trial: false }]);
    assert.deepEqual(Object.keys(u.body).sort(), Object.keys(r.body).sort());
  }
});

test("off, or a request that names a field, a level, a source or the step: as before, and no line", async () => {
  for (const [share, q] of [["0", ""], [undefined, ""], ["yes", ""], ["80", "&field=x"], ["80", "&level=hard"], ["80", "&source=test"]]) {
    setup(share);
    const r = await ask(`kind=step${q}`, IN);
    assert.equal(r.status, 200);
    assert.ok(r.body.problem.id.startsWith(B), `${share} ${q}`);
    assert.equal(logs.length, 0);
  }
  setup("80");
  assert.equal((await ask(`problem=${young}`, IN)).body.problem.id, young);
  assert.equal(logs.length, 0);
});

test("on: every check of a drawn step stays: on main, solved, a sibling disproved, released lately, held, the last one: an old step", async () => {
  for (const [what, change] of [
    ["on main", () => { state.onMain = [`proofs/${young}.lean`]; }],
    ["solved", () => { state.solved = [{ problem_id: young, polarity: "proof" }]; }],
    ["a sibling disproved", () => { state.solved = [{ problem_id: held, polarity: "disproof" }]; }],
    ["released lately", () => { state.norepeat = { released: [young] }; }],
    ["held", () => { state.live.set(young, 1); }],
    ["the last one", () => { state.solved = [{ problem_id: held, polarity: "proof" }]; }],
  ]) {
    setup("25");
    change();
    const r = await ask("kind=step", IN);
    assert.equal(r.status, 200, what);
    assert.ok(r.body.problem.id.startsWith(B), `${what}: ${r.body.problem.id}`);
    assert.equal(state.reads, 1, what);
    assert.deepEqual(logs, [{ event: "desk_step_draw", id: r.body.problem.id, from: "usual", trial: true }], what);
  }
});

test("on with DESK_TEAM_SHARE: the team's draw first, on both sides alike", async () => {
  const mate = `${B}.R1.H1`;
  for (const [dice, from] of [[0, "team"], [0.9, "young"]]) {
    setup("25", [row(young), row(held), ...old.slice(0, 4)]);
    process.env.DESK_TEAM_SHARE = "50";
    state.live = Object.assign(new Map([[mate, 1]]), { at: now });
    let first = true;
    Math.random = () => (first ? (first = false, dice) : realRandom());
    const id = (await ask("kind=step", IN)).body.problem.id;
    assert.equal(id.startsWith(A), from === "young", id);
    assert.deepEqual(logs.filter((l) => l.event === "desk_step_draw"), [{ event: "desk_step_draw", id, from, trial: true }]);
  }
});

test("200,000 steps: looked through in a fraction of a second", () => {
  const all = JSON.parse(JSON.stringify(Array.from({ length: 200_000 }, (_, i) => row(`P${i >> 1}.R1.H1.R1.H${1 + (i % 2)}`, i % 20 < 2 ? 5 : 500)))), open = all.map((r) => ({ id: r[0] }));
  const t = performance.now(), n = youngSteps(all, open, none, new Map(), now).length, ms = performance.now() - t;
  assert.equal(n, 20_000);
  assert.ok(ms < 1000, `${ms} ms`);
});
