// DESK_GATHER_SHARE and DESK_TEAM_BEAT (lib/gather.ts, lib/teambeat.ts, 1 Jan 2027): off by default. On, a share of the requests for
// any whole problem gets an open step of a split open problem others are on, never their step; and the heartbeat names them and
// brings their new notes. The rules alone first, then both routes for real on small stubs (EXAMPLE ids).
// Run: node --experimental-strip-types --no-warnings --test tests/gather.test.mjs   (Node 22.15+)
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
    export const getStepRows = async (ttl, near) => { (globalThis.__deskStub.listReads ??= []).push(near); return globalThis.__deskStub.rows; };`,
  "@/lib/team": `export const beatTeam = async () => structuredClone(globalThis.__deskStub.beat); export const getFeed = async (id) => { globalThis.__deskStub.feedReads = (globalThis.__deskStub.feedReads ?? 0) + 1; if (globalThis.__deskStub.feedDown) throw new Error("down"); if (globalThis.__deskStub.feedHang) return new Promise(() => {}); return { team: (globalThis.__deskStub.team ?? {})[id] ?? [], notes: (globalThis.__deskStub.notes ?? {})[id] ?? [] }; }, claimTeam = async (id) => { (globalThis.__deskStub.claimed ??= []).push(id); return { lease: "00000000-0000-0000-0000-000000000001", boardOn: false, team: (globalThis.__deskStub.claimTeam ?? {})[id] ?? [] }; }, deadEnds = async () => [];`,
  "@/lib/desk": `export const isBioLease = () => false, UUID = /^[0-9a-f-]{36}$/;
    export const bioLimit = async () => null, json = (b, status = 200) => new Response(JSON.stringify(b), { status }), clientIp = () => "1.1.1.1", guarded = (h) => h;`,
  "@/lib/points": `export const points = () => 10, quotePoints = points, csPoints = () => 65, utilityOf = () => 1;`,
  "@/lib/site": `export const SITE = "https://example.invalid", REPO = "example/test";`,
  "@/lib/collab": `export const teamFields = () => ({}), roleTask = () => "task", suggestFor = () => globalThis.__deskStub.boardSuggest ?? null;`,
  "@/content/event.json": `export default { title: "ended", start: "2000-01-01T00:00:00Z", end: "2000-01-02T00:00:00Z", problems: [] };`,
  "@/lib/event": `export const guideFor = () => null, inEvent = () => false, isEventStep = () => false, valueOnly = () => false, routeAll = false;`,
  "@/lib/pendingprs": `export const getPending = async () => new Map(), pendingCapped = () => new Set(), pendingError = (id) => ({ error: "proof_pending", id }), pendingStale = () => globalThis.__pendingStale ?? new Map();`,
  "@/lib/deskoffline": `export const countHandout = async () => {}, dbDown = () => false, OFFLINE_LEASE = /^offline/, degradedBeat = () => ({ degraded: true }), DEGRADED_NEXT = {}, offlineLease = () => "x", offlineScores = async (m) => m;`,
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

const beatRoute = (await import("../app/api/desk/beat/route.ts")).POST;
const { asksAnyWhole, bond, gatherShare, gatherSteps, beatNotes, liveTrees, NOTE_CHARS, teamBeatOn, treeMates, treeOf, treeTeam, TREE_MAX } = await import("../lib/gather.ts");
const row = (id, solved = 0, points = 5) => [id, points, solved, "x", "2026-12-01T00:00:00Z", "g:1#*"];
const ids = (l) => l.map((x) => x.id).sort();
const liveMap = (ids, age = 0) => Object.assign(new Map(ids.map((id) => [id, 1])), { at: Date.now() - age });

test("the switches: a whole percent up to 50, and exactly \"1\"", () => {
  for (const [v, want] of [["40", 0.4], ["80", 0.5], ["0", 0], ["", 0], [null, 0], ["on", 0], ["2.5", 0], ["100", 0], [40, 0]]) assert.equal(gatherShare(v), want, String(v));
  assert.deepEqual(["1", "0", "", undefined, "true"].map((v) => teamBeatOn(v ?? null)), [true, false, false, false, false]);
});

test("which requests: any whole problem, nothing named", () => {
  const asks = (o) => asksAnyWhole((k) => o[k] ?? "");
  for (const o of [{}, { kind: "known" }, { kind: "open" }, { kind: "open", event: "0" }]) assert.equal(asks(o), true, JSON.stringify(o));
  for (const o of [{ kind: "step" }, { kind: "impact" }, { kind: "warmup" }, { problem: "X" }, { level: "hard" }, { kind: "open", source: "s" }, { field: "f" }]) assert.equal(asks(o), false, JSON.stringify(o));
});

test("what two statements of a tree are to each other", () => {
  assert.equal(treeOf("X.v.R1.H2.R12.H4"), "X.v");
  assert.equal(treeOf("X.v"), null);
  assert.equal(bond("X.R1.H1", "X.R1.H2"), "X.R1");
  assert.equal(bond("X.R1.H1.R2.H1", "X.R1.H2.R1.H3"), "X.R1");
  assert.equal(bond("X.R1.H1.R2.H1", "X.R1.H1.R2.H2"), "X.R1.H1.R2");
  assert.equal(bond("X.R1.H1", "X.R2.H1"), null, "two ways to prove X");
  assert.equal(bond("X.R1.H1.R1.H1", "X.R1.H1.R2.H1"), null);
  assert.equal(bond("X.R1.H1", "X.R1.H1.R1.H2"), "line");
  assert.equal(bond("X", "X.R1.H1"), "line");
  assert.equal(bond("X.R1.H1", "X.R12.H1"), null);
  assert.equal(bond("X.R1.H1", "X.R1.H1"), "line");
  assert.equal(bond("X.R1.H1", "XY.R1.H2"), null);
});

test("which trees: recent list, accepted, nobody on the problem itself, not full", () => {
  const full = Array.from({ length: TREE_MAX }, (_, i) => `F.R${i + 1}.H1`);
  const live = liveMap(["X.R1.H1", "X.R1.H2.R1.H1", "Y.R1.H1", "Y", "N.R1.H1", "W", ...full]);
  assert.deepEqual(liveTrees(live, (id) => id !== "N"), ["X"]);
  live.at -= 100_000;
  assert.deepEqual(liveTrees(live, () => true), [], "over 90 s old");
  assert.deepEqual(liveTrees(new Map([["X.R1.H1", 1]]), () => true), [], "no known age");
});

test("which steps: needed with a live one; not split, live, above or below it, ranked down; something proved", () => {
  const rows = ["X.R1.H1", "X.R1.H2", "X.R1.H3", "X.R2.H1", "X.R1.H1.R1.H1", "X.R1.H1.R1.H2", "X.R1.H2.R1.H1", "X.R1.H2.R1.H2", "Z.R1.H1", "Z.R1.H2"].map((id) => row(id, id === "X.R1.H2.R1.H2" ? 1 : 0));
  const open = rows.filter((r) => !r[2]).map((r) => ({ id: r[0] }));
  const at = (live, rank, r = rows) => ids(gatherSteps("X", r, open, liveMap(live), rank));
  assert.deepEqual(at(["X.R1.H1.R1.H1"]), ["X.R1.H1.R1.H2", "X.R1.H2.R1.H1", "X.R1.H3"], "never X.R2, another way to prove X");
  assert.deepEqual(at(["X.R1.H1.R1.H1"], (id) => (id === "X.R1.H1.R1.H2" ? 2 : 0)), ["X.R1.H2.R1.H1", "X.R1.H3"]);
  assert.deepEqual(at(["X.R1.H1.R1.H1", "X.R1.H1.R1.H2", "X.R1.H3"]), ["X.R1.H2.R1.H1"]);
  assert.deepEqual(at(["X.R1.H1", "X.R1.H2"]), ["X.R1.H3"], "nothing under a live step");
  assert.deepEqual(at(["X.R2.H1"]), []);
  assert.deepEqual(at([]), []);
  assert.deepEqual(at(["X.R1.H1.R1.H1"], undefined, rows.map((r) => row(r[0]))), [], "nothing proved yet");
  assert.deepEqual(at(["X.R1.H1.R1.H1"], undefined, rows.map((r) => ({ id: r[0], solved: r[2] === 1 }))), ["X.R1.H1.R1.H2", "X.R1.H2.R1.H1", "X.R1.H3"], "whole steps in the list too");
});

test("teammates: the closest first, three at most; no handle in what is said", () => {
  const live = liveMap(["X.R1.H1", "X.R1.H2.R1.H2", "X.R1.H2.R1.H3", "X.R1.H3", "X.R2.H1", "X", "Q.R1.H1"]);
  assert.deepEqual(treeMates("X.R1.H2.R1.H1", live), ["X.R1.H2.R1.H2", "X.R1.H2.R1.H3", "X.R1.H1"]);
  assert.deepEqual(treeMates("X", liveMap(["X", "X.R1.H1", "X.R2.H1"])), ["X.R1.H1", "X.R2.H1"], "an agent on the problem itself hears of its steps");
  assert.equal(treeTeam("Q.R1.H1", live, ""), null);
  assert.deepEqual(treeTeam("X.R2.H2", live, "https://e.invalid").team.notes, ["https://e.invalid/api/desk/board?problem=X.R2.H1", "https://e.invalid/api/desk/board?problem=X"]);
});

test("notes: after since, the newest three in order, long ones cut, each with its step; a young one waits, and last_note waits for it", () => {
  const now = Date.now(), n = (id, age, note = "DONE: a lemma") => ({ id, handle: "h", at: new Date(now - age).toISOString(), note });
  const feeds = [{ id: "X.R1.H1", notes: [n(1, 9e6), n(4, 8e6), n(6, 7e6), n(9, 60_000)] }, { id: "X.R1.H3", notes: [n(5, 75e5, "a".repeat(NOTE_CHARS + 1)), n(7, 6e6)] }];
  const got = beatNotes([], feeds, 1, now);
  assert.deepEqual(got.notes.map((x) => [x.id, x.on, x.handle]), [[5, "X.R1.H3", "h on X.R1.H3"], [6, "X.R1.H1", "h on X.R1.H1"], [7, "X.R1.H3", "h on X.R1.H3"]]);
  assert.match(got.notes[0].note, /a\.\.\. \(the rest: tools\/oma\.sh board X\.R1\.H3\)$/);
  assert.deepEqual([got.last_note, beatNotes([], feeds, 7, now)], [7, { notes: [], last_note: 7 }]);
  const own = [n(8, 90_000), n(10, 30_000)];
  const first = beatNotes(own, feeds, 7, now), second = beatNotes(own.filter((x) => x.id > first.last_note), feeds, first.last_note, now + 120_000);
  assert.deepEqual([first.notes.map((x) => x.id), first.last_note], [[8, 10], 7], "the agent's own problem's at once; 9 may be missing from a copy");
  assert.deepEqual([second.notes.map((x) => x.id), second.last_note], [[8, 10, 9], 10], "the young one comes with the next beat");
  assert.deepEqual(beatNotes([n(3, 9e6)], [{ id: "X.R1.H1", notes: null }], 2, now).last_note, 2, "a feed that could not be read: nothing passed over");
});

// --- the desk ------------------------------------------------------------------------------------------------------------
const logs = [], realLog = console.log;
console.log = (x, ...rest) => { if (x?.event === "desk_gather_draw") logs.push(x); else realLog(x, ...rest); };
const realRandom = Math.random;
test.after(() => { console.log = realLog; Math.random = realRandom; delete process.env.DESK_GATHER_SHARE; delete process.env.DESK_TEAM_BEAT; delete process.env.DESK_TEAM_SHARE; });
const mate = `${A}.R1.H1`, beside = `${A}.R1.H2`, done = `${A}.R1.H3`;
/** dice: the request's own first number (the share's); the draws after it are really random. */
const setup = (share = "50", dice = 0) => {
  reset([]);
  if (share === undefined) delete process.env.DESK_GATHER_SHARE; else process.env.DESK_GATHER_SHARE = share;
  let first = true;
  Math.random = () => (first ? (first = false, dice) : realRandom());
  Object.assign(state, { rows: [row(mate), row(beside), row(done, 1), row(`${B}.R1.H1`), row(`${B}.R1.H2`)], live: liveMap([mate]), down: false, solved: [], norepeat: undefined,
    claimed: [], claimTeam: {}, team: {}, notes: {}, listReads: [], feedReads: 0 });
  logs.length = 0;
};
const whole = (r) => assert.ok([A, B].includes(r.body.problem?.id), JSON.stringify(r.body).slice(0, 300));

test("on: a request for any whole problem gets the step beside the live one, says so, and reads that problem's rows only", async () => {
  for (const q of ["", "kind=open", "kind=known"]) {
    setup();
    const r = await ask(q);
    assert.equal(r.status, 200, JSON.stringify(r.body));
    assert.equal(r.body.problem.id, beside, q);
    assert.equal(r.body.problem.kind, "step");
    assert.deepEqual([r.body.treeTeam.problem, r.body.treeTeam.steps], [A, [mate]]);
    assert.equal(r.body.suggest.action, "team");
    assert.equal(r.body.steered.from, A);
    assert.deepEqual([state.claimed, state.listReads, state.reads], [[beside], [A], 1]);
    assert.deepEqual(logs, [{ event: "desk_gather_draw", id: beside, steps: 1 }]);
  }
});

test("off, outside the share, or a request that names something: as before, no list of steps read", async () => {
  for (const [share, dice, q] of [["0", 0, "kind=open"], [undefined, 0, "kind=open"], ["yes", 0, "kind=open"], ["30", 0.3, "kind=open"], ["50", 0, "kind=open&source=test"], ["50", 0, `problem=${B}`]]) {
    setup(share, dice);
    if (share === undefined) delete process.env.DESK_GATHER_SHARE;
    const r = await ask(q);
    whole(r);
    assert.ok(!("treeTeam" in r.body) && !("steered" in r.body), q);
    assert.deepEqual([state.listReads, logs], [[], []]);
  }
  setup();
  const named = await ask(`problem=${beside}`);
  assert.equal("treeTeam" in named.body || "steered" in named.body, false);
});

test("a tree with few steps to give gets few of the draws: one step, 2 in 100, whatever the share", async () => {
  for (const [dice, open, joins] of [[0.019, 1, true], [0.021, 1, false], [0.021, 2, true], [0.3, 2, false], [0.3, 20, true]]) {
    setup("50", dice);
    state.rows = [row(mate), row(done, 1), ...Array.from({ length: open }, (_, i) => row(`${mate.replace("H1", "H2")}.R${i + 1}.H1`))];
    const r = await ask("kind=open");
    assert.equal(r.status, 200);
    assert.equal("steered" in r.body, joins, `${dice}, ${open}`);
    if (!joins) { whole(r); assert.equal(r.body.problem.kind, "open"); }
  }
});

test("on, and no step to give: the whole problem they asked for, of the kind they asked for", async () => {
  for (const [what, change] of [
    ["both steps live", () => { state.live = liveMap([mate, beside]); }],
    ["someone on the problem itself", () => { state.live = liveMap([mate, A]); }],
    ["nothing proved", () => { state.rows = state.rows.map((r) => row(r[0])); }],
    ["old list", () => { state.live = liveMap([mate], 100_000); }],
    ["no age", () => { state.live = new Map([[mate, 1]]); }],
    ["database down", () => { state.down = true; }],
    ["on main", () => { state.onMain = [`proofs/${beside}.lean`]; }],
    ["solved", () => { state.solved = [{ problem_id: beside, polarity: "proof" }]; }],
    ["a step of it disproved", () => { state.solved = [{ problem_id: done, polarity: "disproof" }]; }],
    ["the problem solved", () => { state.solved = [{ problem_id: A, polarity: "proof" }]; }],
    ["released lately", () => { state.norepeat = { released: [beside] }; }],
  ]) {
    setup();
    change();
    const r = await ask("kind=open");
    assert.equal(r.status, 200, `${what}: ${JSON.stringify(r.body)}`);
    whole(r);
    assert.equal(r.body.problem.kind, "open", what);
    assert.ok(!("steered" in r.body) && !logs.length, what);
  }
});

// --- the heartbeat ---------------------------------------------------------------------------------------------------------
const LEASE = "00000000-0000-0000-0000-000000000001";
const beat = async (q = `&problem=${beside}`) => { const r = await beatRoute(new Request(`https://example.invalid/api/desk/beat?lease=${LEASE}${q}`, { method: "POST" })); return { status: r.status, body: await r.json() }; };
const old = new Date(Date.now() - 600_000).toISOString();
const beatSetup = (on = "1") => {
  setup("0");
  process.env.DESK_TEAM_BEAT = on;
  state.beat = { ok: true, role: "lead", team: [], notes: [{ id: 3, handle: "me", at: old, note: "mine" }], last_note: 3, boardOn: false };
  state.notes = { [mate]: [{ id: 2, handle: "other", at: old, note: "PLAN: x" }, { id: 8, handle: "other", at: old, note: "DONE: y" }] };
  state.boardSuggest = null;
};

test("heartbeat, on: who is on the tree, their notes after since, last_note raised so that they come once", async () => {
  beatSetup();
  const r = (await beat(`&problem=${beside}&since=2`)).body;
  assert.deepEqual(r.treeTeam.steps, [mate]);
  assert.deepEqual(r.notes.map((n) => [n.id, n.handle]), [[3, "me"], [8, `other on ${mate}`]]);
  assert.equal(r.last_note, 8);
  assert.equal(r.suggest.action, "team");
  const next = (await beat(`&problem=${beside}&since=8`)).body;
  assert.deepEqual([next.last_note, next.treeTeam.steps], [8, [mate]]);
  // (the database says which problem the lease is on: a beat without problem=, as lts_beat sends)
  state.beat.problem = beside;
  assert.deepEqual((await beat("&since=2")).body.treeTeam.steps, [mate]);
});

test("heartbeat, on, as the client sends it (since: the last_note it got): each note once, last_note never goes back, mates or not", async () => {
  beatSetup();
  // (the database answers the notes of this problem alone after since, and its newest one whatever since is)
  const mine = state.beat.notes, seen = [], lasts = [];
  let since = 0;
  for (const live of [[mate], [mate], [mate], [], [], [mate], [mate]]) {
    state.live = liveMap([beside, ...live]);
    state.beat.notes = mine.filter((n) => n.id > since);
    const r = (await beat(`&problem=${beside}&since=${since}`)).body;
    seen.push(...r.notes.map((n) => n.id));
    lasts.push(since = r.last_note);
  }
  assert.deepEqual([seen, lasts], [[3, 2, 8], [8, 8, 8, 8, 8, 8, 8]]);
});

test("heartbeat, on: a teammate's note of a minute ago is not lost when the agent's own problem has a newer one", async () => {
  beatSetup();
  const t = Date.now(), at = (ms) => new Date(t - ms).toISOString(), realNow = Date.now;
  const own = [{ id: 12, handle: "me", at: at(30_000), note: "mine" }];
  state.notes = { [mate]: [{ id: 11, handle: "other", at: at(60_000), note: "DONE: y" }] };
  Object.assign(state.beat, { notes: own, last_note: 12 });
  const r = (await beat(`&problem=${beside}&since=8`)).body;
  assert.deepEqual(r.notes.map((n) => n.id), [12]);
  try {
    Date.now = () => t + 180_000;
    state.live = liveMap([mate]);
    state.beat.notes = own.filter((n) => n.id > r.last_note);
    const next = (await beat(`&problem=${beside}&since=${r.last_note}`)).body;
    assert.ok(next.notes.some((n) => n.id === 11), JSON.stringify(next));
    assert.equal(next.last_note, 12);
  } finally { Date.now = realNow; }
});

test("heartbeat: off, nobody there, an old list, or feeds that fail or hang: the answer as it was, never an error", async () => {
  beatSetup("0");
  const plain = (await beat()).body;
  assert.equal("treeTeam" in plain || "suggest" in plain, false);
  assert.equal(state.feedReads, 0);
  for (const [what, change] of [["nobody", () => { state.live = liveMap([beside]); }], ["old list", () => { state.live = liveMap([mate], 100_000); }], ["hang", () => { state.feedHang = true; }]]) {
    beatSetup();
    change();
    const r = await beat();
    state.feedHang = false;
    assert.equal(r.status, 200);
    assert.deepEqual(r.body, plain, what);
  }
  beatSetup();
  state.feedDown = true;
  const r = (await beat()).body;
  state.feedDown = false;
  assert.deepEqual([r.treeTeam.steps, r.notes.length, r.last_note], [[mate], 1, 0], "nothing is passed over");
});

test("heartbeat with the task board: the board's own suggestion stays", async () => {
  beatSetup();
  state.beat.boardOn = true;
  state.boardSuggest = { action: "take", text: "x" };
  assert.equal((await beat()).body.suggest.action, "take");
  state.boardSuggest = null;
  assert.equal((await beat()).body.suggest.action, "team");
});
