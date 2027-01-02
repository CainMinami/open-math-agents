// (LEAN_SOLVED) The merged solved list's copy (json1:ledger-merged-solved:c1: /api/solved, the badges, the date the MCP tools give as
// accepted_proofs_as_of) made by the minute job without holding the ledger (lib/leansolved.ts, lib/leanworld.ts with `credits`).
//  - It is, byte for byte, the copy the merges make (lib/db.ts renewMerges): on random ledgers against lib/ledgercore.ts mergeSolved
//    (points, twins, settled reductions, closures with their contributors, the escrow of the steps' points on both sides of its date,
//    the database's rows in any order and in every form it may give them), and in a run against the merges themselves.
//  - A read that fails or is cut publishes nothing, and neither does a list with fewer rows than the copy stored, nor one that is no
//    newer than it: the last copy stays as it is.
//  - Its date is the oldest of the moment it began and the dates of the stored lists it read; never the moment it is stored.
//  - What it was not written for is left to the merges, with one line in the log that says why and carries no data.
//  - With the switch on, the merges no longer store a list over one that is as new or newer; with it off, nothing here runs.
//  - At production's size (SYNTHETIC, tests/lean_stats_world.mjs) it runs under a 96 MB heap, where the merges cannot.
// Run: node --experimental-strip-types --no-warnings --test tests/lean-solved.test.mjs   (Node 22.6+; about 3 minutes, 1 GB.
//      LEAN_STATS_SCALE=0.1 makes the last test ten times smaller)
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import { generate, install, installWorld, makeWorld, settle, written } from "./lean_stats_world.mjs";

install();
const LIST = "json1:ledger-merged-solved:c1", STATS = "json1:ledger-merged-stats", LISTS = ["v1:steps_compact?{}", "v1:solved_compact?{}", "v1:stats?{}"];
const ON = { LEAN_STATS: "1", LEAN_SOLVED: "1" };
/** The mark of the last attempt (lib/db.ts LEAN_LIST_MARK). */
const MARK = "lean-solved:tried";
const SMALL = await generate(0.02, 1); // (4,300 entries)
const T = SMALL.info.T1 + 660_000;
let isolates = 0;
/** A world of its own over a copy of these stores, and one fresh isolate on it. ctl.op decides what each read and write does. */
async function world(data, { vars = ON, now = T } = {}) {
  const ctl = { op: () => null, trace: [] };
  const w = makeWorld({ kv: new Map(data.kv), db: new Map(data.db), info: data.info }, { now, vars, op: (label, state) => { ctl.trace.push(label); return ctl.op(label, state); } });
  w.logged = (x) => { if (x?.event === "lean_solved" || x?.event === "lean_stats") ctl.trace.push(`LOG ${x.event} ${x.outcome} ${x.why}`); };
  installWorld(w);
  let lib = await import(`../lib/db.ts?s=${++isolates}`);
  const run = async () => { installWorld(w); const keys = await lib.renewLedgerMerges(); await settle(); return keys; };
  /** The minute job as production has it: the merges get nowhere (there, they run out of memory). Here every read they make after
   * their first one fails: they keep every copy as it is. The lean steps come before them and read as usual. */
  const cutRun = async () => {
    let merges = false;
    ctl.op = (l) => { merges ||= l.includes("active_ids"); if (merges && l.startsWith("db ")) return 503; if (merges && l.startsWith("kv.get ledger:")) throw new Error("the merges are cut off"); return null; };
    try { return await run(); } finally { ctl.op = () => null; }
  };
  const lean = async () => { installWorld(w); const how = await lib.leanSolvedCopy(); await settle(); return how; };
  /** Later, in a fresh isolate of another data centre. */
  const later = async (minutes) => { w.state.now += minutes * 60_000; w.colo.clear(); lib = await import(`../lib/db.ts?s=${++isolates}`); w.state.puts.length = 0; w.state.logs.length = 0; ctl.trace.length = 0; };
  const said = (event = "lean_solved") => w.state.logs.filter((l) => l.event === event).map((l) => [l.outcome, l.why]);
  return { w, ctl, run, cutRun, lean, later, said, bytes: (k) => w.kv.get(k) };
}
const same = (a, b, what) => assert.ok(a && b && Buffer.compare(a, b) === 0, `${what}: ${a?.length} and ${b?.length} bytes`);
const json = (b) => JSON.parse(b.toString("utf8"));
const dateOf = (b) => Number(/^\{"at":(\d+)/.exec(b.subarray(0, 40).toString("latin1"))[1]);
const redate = (x, key, at) => { const b = x.bytes(key), head = /^\{"at":\d+/.exec(b.subarray(0, 40).toString("latin1"))[0]; x.w.kv.set(key, Buffer.concat([Buffer.from(`{"at":${at}`), b.subarray(head.length)])); };
/** The rows of a copy, whatever its date. */
const undated = (b) => b.subarray(b.indexOf(","));
const forget = (x, ...keys) => { for (const k of keys) x.w.kv.delete(k); };
const text = (v) => Buffer.from(JSON.stringify(v));
const ALL = ["ledger-merged-stats", "ledger-active-ids", "ledger-merged-solved:c1", "live-copy:v1", "ledger-merged-lb2:", "badge-copy:v1", "ledger-merged-lb2:1440", "ledger-merged-lb2:60", "ledger-merged-lb2:10"];

// ---- the list itself, against lib/ledgercore.ts, on random ledgers ----
const { computeWorld, extraCredits, mergeSolved, prKey, LEDGER_SHARD, upsertEntry, ESCROW_FROM } = await import("../lib/ledgercore.ts");
const { ledgerStepIndex } = await import("../lib/steps.ts");
const { LeanWorld, Unfit } = await import("../lib/leanworld.ts");
const { RowBytes, rowOf, mergedOrder, listBody } = await import("../lib/leansolved.ts");
const { compactSolved, compactSolvedList, expandSolvedList } = await import("../lib/solvedrows.ts");
const TWINS = JSON.parse(fs.readFileSync(new URL("../data/twins.json", import.meta.url), "utf8")).pairs;

const REPO = "lefttosolve2/open-math-agents"; // (its links have a short form, lib/solvedrows.ts)
let seed = 1;
const rnd = () => { seed = (seed + 0x6d2b79f5) >>> 0; let t = seed; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const int = (n) => Math.floor(rnd() * n), pick = (a) => a[int(a.length)];
const T0 = Date.parse("2026-12-15T00:00:00Z"); // (the settled rule is from 22 Dec: both sides of it)

/** One random ledger with its catalogue and the database's steps (as tests/lean-world.test.mjs makes them, with points that differ). */
function ledger(size) {
  const cat = new Map();
  const names = Array.from({ length: 4 + int(8) }, (_, i) => pick(["oeis-a", "Erdos", "mo-", "X.R", "a.b.c_"]) + i);
  // (a real pair of twins, lib/taken-core.ts: a first solve of one makes the other's worth 0 from 22 Dec)
  if (names.length > 5) [names[0], names[1]] = pick(TWINS);
  for (const id of names) cat.set(id, { difficulty: 10 + int(60), kind: pick(["open", "open", "known", "warmup", "unformalized"]), ...(rnd() < 0.3 ? { fame: int(100) } : {}),
    ...(rnd() < 0.15 ? { was: { kind: pick(["open", "known"]), until: new Date(T0 + int(40) * 43_200_000).toISOString() } } : {}) });
  const problem = (id) => cat.get(id);
  const ids = [...names, "nobody-knows-this"], entries = [], dbSteps = [];
  const handles = ["alice", "Alice", "bob", "carol-bot", "dave", "Ève"];
  const used = new Set();
  for (let i = 0; i < size; i++) {
    let pr = 1 + int(size * 3);
    while (used.has(pr)) pr++;
    used.add(pr);
    const at = new Date(T0 + int(40) * 43_200_000 + (rnd() < 0.3 ? 0 : int(1000))).toISOString(); // (many ties)
    const base = { pr, handle: pick(handles), agent: pick(["A", "agent \"two\"", null]), model: pick(["M", null]), merged_at: at, polarity: "proof", hyps: null };
    const r = rnd();
    if (r < 0.34) {
      const target = pick(ids), n = 1 + int(4), rid = `${target}.R${n}`, hyps = pick([null, 1, 2, 2, 3, 4, 5]);
      entries.push({ ...base, path: rnd() < 0.05 ? `reductions/${rid}.txt` : `reductions/${rid}.lean`, kind: "reduction", id: rid, hyps });
      const count = hyps ?? 2 + int(3);
      for (let k = 1; k <= Math.min(4, count); k++) ids.push(`${rid}.H${k}`);
      if (rnd() < 0.5) for (let k = 1; k <= Math.min(4, count); k++) if (rnd() < 0.9) dbSteps.push([`${rid}.H${k}`, pick([0, 1, 2, 5, 9, 40]), 0, base.handle, at, `g:${pr}#*`, ...(rnd() < 0.2 ? [pick([{ blocked: true }, {}, null])] : [])]);
    } else if (r < 0.42) entries.push({ ...base, path: `statements/${pick(names)}.lean`, kind: "statement", id: pick(ids) });
    else if (r < 0.46) entries.push({ ...base, path: "proofs/x.lean", kind: "shorter", id: pick(ids) });
    else {
      const id = pick(ids);
      entries.push({ ...base, path: `proofs/${id}.lean`, kind: "proof", id, polarity: rnd() < 0.15 ? "disproof" : "proof" });
    }
  }
  // (a step listed twice by the database: the last row's points are the step's)
  if (dbSteps.length && rnd() < 0.3) dbSteps.push([dbSteps[0][0], 7, 0, "bob", new Date(T0).toISOString(), "g:1#*"]);
  return { problem, entries, dbSteps, ids, handles };
}
function parts(entries, twice = 0.2) {
  const byShard = new Map();
  for (const e of entries) {
    const k = Math.floor(e.pr / LEDGER_SHARD), list = byShard.get(k) ?? byShard.set(k, []).get(k);
    list.push(rnd() < twice ? upsertEntry({ ...e, handle: "old-name", merged_at: new Date(Date.parse(e.merged_at) + (int(3) - 1) * 5000).toISOString() }, e) : e);
  }
  return [...byShard.values()];
}
/** The database's list for a world: some of its first solves with the points in full (it records them so), in the forms it may give a
 * row, and rows the ledger lacks: steps proved or refuted by anyone, the author of their reduction among them, in any case. */
function dbList(w, old) {
  const rows = [];
  const pg = (iso) => (rnd() < 0.5 ? iso : iso.replace(/\.(\d{3})Z$/, (_, ms) => `.${ms}${int(1000)}+00:00`)); // (the database's own form of a date)
  for (const c of old.firsts.values()) {
    if (c.problem_id.includes(":")) continue;
    const r = rnd();
    if (r < 0.45) rows.push(compactSolved({ ...c, points: c.held ?? c.points, created_at: pg(c.created_at) }));
    else if (r < 0.5) rows.push(compactSolved({ ...c, problem_id: "another-id", pr_url: c.pr_url.replace(/#closed$/, "") }));
    else if (r < 0.55) { const x = compactSolved({ ...c, points: c.held ?? c.points }); x[5] = c.pr_url; x[4] = c.polarity; if (x.length === 8) x.push(null); rows.push(x); } // (long link, polarity as a word, a null 9th field)
  }
  for (let i = 0; i < 6; i++) {
    const id = pick(w.ids);
    rows.push([id, pick([...w.handles, "ALICE", "BOB", null]), pick(["A", null]), null, pick([0, 0, 1, "disproof", "other"]), pick(["g:77", "s:5", "https://example.org/x"]), pick([0, 3, 12.5]), pg(new Date(T0 + int(40) * 43_200_000).toISOString()), ...(rnd() < 0.3 ? [["z", "a"]] : [])]);
  }
  const how = rnd();
  if (how < 0.35) rows.sort(() => rnd() - 0.5);
  else if (how < 0.7) rows.sort((a, b) => (a[7] < b[7] ? 1 : a[7] > b[7] ? -1 : 0));
  return rows;
}
function leanText(w, lists, rows, escrowFrom, at = 7) {
  const L = new LeanWorld(w.problem, LEDGER_SHARD, undefined, true, escrowFrom);
  L.addStepRows(w.dbSteps);
  for (const list of lists) L.addEntries(list);
  L.fold();
  const out = new RowBytes(), dates = [];
  // (as they come from a parse of the list's text)
  for (const r of JSON.parse(JSON.stringify(rows))) { const x = rowOf(L, r); out.add(x.text); dates.push(x.at); }
  const extras = L.extraRows(REPO);
  for (const s of extras) { out.add(JSON.stringify(compactSolved(s))); dates.push(s.created_at); }
  const { body, chars } = listBody(out, mergedOrder(dates, rows.length), at);
  return { text: Buffer.from(body).toString("utf8"), chars, extras: extras.length };
}

test("random ledgers: the text of the list is the one mergeSolved gives, byte for byte", (t) => {
  let extras = 0, held = 0, heldRows = 0, closures = 0, twinZero = 0, unsorted = 0, plain = 0;
  for (let round = 0; round < 1200; round++) {
    seed = round + 1;
    const w = ledger(round % 7 === 0 ? 400 : 20 + int(120)), lists = parts(w.entries), merged = lists.flat();
    // (the escrow from its real date, before every entry here, or from the middle of them)
    const escrowFrom = round % 3 === 0 ? T0 + 10 * 86_400_000 : ESCROW_FROM;
    const old = computeWorld(merged, w.problem, ledgerStepIndex(w.dbSteps), REPO, escrowFrom, [], []);
    const rows = round % 11 === 0 ? dbList(w, old).filter((r) => !old.firsts.has(r[0])) : dbList(w, old);
    const db = expandSolvedList(JSON.parse(JSON.stringify(rows)));
    const extra = extraCredits(old, db), list = mergeSolved(db, extra, old);
    const want = JSON.stringify({ at: 7, value: compactSolvedList(list) });
    const got = leanText(w, lists, rows, escrowFrom);
    assert.equal(got.text, want, `round ${round}`);
    assert.equal(got.chars, want.length, `round ${round}: the text's length`);
    extras += got.extras;
    held += extra.filter((c) => c.held).length;
    heldRows += db.filter((s, i) => s.points > 0 && list.some((x) => x.points === 0 && x.problem_id === s.problem_id && x.created_at === s.created_at && x.pr_url === s.pr_url)).length;
    closures += extra.filter((c) => c.pr_url.endsWith("#closed") && c.contributors.length).length;
    twinZero += [...old.firsts.values()].filter((c) => c.points === 0 && !c.held && w.problem(c.problem_id)?.kind !== "unformalized" && TWINS.some((p) => p.includes(c.problem_id))).length;
    if (extra.length && rows.some((r, i) => i && r[7] > rows[i - 1][7])) unsorted++;
    if (!got.extras) plain++;
  }
  // (the cases were really met)
  t.diagnostic(JSON.stringify({ extras, held, heldRows, closures, twinZero, unsorted, plain }));
  assert.ok(extras > 8_000 && held > 500 && heldRows > 300 && closures > 100 && twinZero > 20 && unsorted > 200 && plain > 0, JSON.stringify({ extras, held, heldRows, closures, twinZero, unsorted, plain }));
});

test("the text is put together from the rows' bytes: any characters, rows larger than a block, each row once", () => {
  const rows = new RowBytes(), texts = ["[\"é\\u0000\",1]", JSON.stringify(["𝔸 \ud800", "x".repeat(1_200_000)]), "[]", JSON.stringify([["a\"b", null], 2.5])];
  for (let i = 0; i < 40_000; i++) texts.push(JSON.stringify([`id-${i}`, "h", null, null, 0, `g:${i}`, i % 7, "2026-12-20T00:00:00.000Z"]));
  for (const t of texts) rows.add(t);
  const order = Int32Array.from(texts.keys()).reverse();
  const { body, chars } = listBody(rows, order, 1798000000000);
  const want = `{"at":1798000000000,"value":[${[...texts].reverse().join(",")}]}`;
  assert.equal(Buffer.from(body).toString("utf8"), want);
  assert.equal(chars, want.length);
  assert.throws(() => rows.copy(0, new Uint8Array(2_000_000), 0), /copied twice/);
  // no row at all, and the order as it came
  assert.equal(Buffer.from(listBody(new RowBytes(), null, 5).body).toString("utf8"), "{\"at\":5,\"value\":[]}");
  assert.equal(mergedOrder(["b", "a"], 2), null);
  assert.deepEqual([...mergedOrder(["a", "c", "b", "c", "a"], 3)], [1, 3, 2, 0, 4]);
});

test("a row of the solved list of another form is refused with a word, never guessed", () => {
  const ok = ["a.R1.H1", "h", null, null, 0, "g:5", 3, "2026-12-20T00:00:00.000Z"];
  const why = (row) => { const L = new LeanWorld(() => undefined, LEDGER_SHARD, undefined, true, 0); L.fold(); try { rowOf(L, row); } catch (e) { assert.ok(e instanceof Unfit, String(e)); return e.why; } return null; };
  assert.equal(why(ok), null);
  assert.equal(why([...ok, ["x"]]), null);
  assert.equal(why([...ok, null]), null);
  for (const bad of [{ problem_id: "a" }, ok.slice(0, 7), [...ok, null, 1], [5, ...ok.slice(1)], ["a", 5, ...ok.slice(2)], [...ok.slice(0, 5), 7, 3, ok[7]], [...ok.slice(0, 6), null, ok[7]], [...ok.slice(0, 6), "3", ok[7]], [...ok.slice(0, 7), 1798000000000], [...ok.slice(0, 7), null]])
    assert.equal(why(bad), "solved_row", JSON.stringify(bad));
  // (the fold's own state is not asked before the fold, nor without `credits`)
  assert.throws(() => new LeanWorld(() => undefined, LEDGER_SHARD).extraRows(REPO), /before the fold/);
  assert.throws(() => { const L = new LeanWorld(() => undefined, LEDGER_SHARD); L.fold(); L.heldRow("a", "h", false, ""); }, /before the fold/);
});

// ---- in the minute job, against the merges ----
test("the lean copy is, byte for byte, the list the merges make; the next one is made from the stored lists and dated by them", async () => {
  for (const [scale, sd] of [[0.02, 1], [0.02, 2], [0.005, 3], [0.06, 4]]) {
    const data = scale === 0.02 && sd === 1 ? SMALL : await generate(scale, sd);
    const old = await world(data, { vars: { LEAN_STATS: "1" } }), alone = await world(data), both = await world(data);
    assert.deepEqual(await old.run(), ALL);
    // the lean step alone, with no copy yet: the list from the database, one write of one key
    assert.equal(await alone.lean(), "made");
    assert.deepEqual(alone.said(), [["made", "ok"]]);
    same(alone.bytes(LIST), old.bytes(LIST), `scale ${scale}, seed ${sd}: the list`);
    assert.deepEqual(alone.w.state.puts.filter(written), [MARK, LIST]);
    assert.equal(alone.bytes(MARK).toString(), String(T));
    assert.deepEqual([...alone.w.colo.keys()].map((u) => new URL(u).pathname).filter((u) => !u.startsWith("/__json_cache/ledger%3A")), ["/__json_cache/ledger-merged-solved%3Ac1"]);
    same(Buffer.from(await (await alone.w.caches.default.match([...alone.w.colo.keys()].find((u) => u.includes("solved")))).arrayBuffer()), old.bytes(LIST), "the data centre's copy");
    const line = alone.w.state.logs.find((l) => l.event === "lean_solved");
    assert.deepEqual(Object.keys(line).sort(), ["chars", "entries", "event", "extras", "ms", "outcome", "solved", "steps", "stored", "why"]);
    assert.deepEqual([line.entries, line.extras, line.solved, line.stored, line.chars], [data.info.entries, data.info.ledgerOnly, data.info.dbSolved, 0, old.bytes(LIST).toString("utf8").length]);
    assert.equal(json(alone.bytes(LIST)).value.length, data.info.dbSolved + data.info.ledgerOnly);
    // in the minute job with both switches: the statistics the lean way first, the list left to the merges in that run (one lean step
    // a run), and every key of the run the same bytes as without the switch
    assert.deepEqual(await both.run(), ALL);
    assert.deepEqual([both.said("lean_stats"), both.said()], [[["made", "ok"]], []]);
    assert.deepEqual(both.w.digest(written), old.w.digest(written), `scale ${scale}, seed ${sd}: every key written`);
    // later the lists' stored copies are newer than the list's (as after a run in which the clock moves): a fresh isolate makes the
    // list from them, not from the database, with their date, where the merges stamp the moment they store
    for (const k of LISTS.slice(0, 2)) { redate(old, k, T + 1000); alone.w.kv.set(k, old.bytes(k)); }
    await old.later(6); await alone.later(6);
    assert.deepEqual(await old.run(), ALL);
    assert.equal(await alone.lean(), "made");
    const before = alone.ctl.trace.slice(0, alone.ctl.trace.indexOf("LOG lean_solved made ok"));
    assert.ok(before.includes(`kv.get ${LISTS[0]}`) && before.includes(`kv.get ${LISTS[1]}`) && !before.some((l) => l.startsWith("db ")), "the lists come from their copies");
    same(undated(alone.bytes(LIST)), undated(old.bytes(LIST)), "the same rows");
    assert.deepEqual([dateOf(alone.bytes(LIST)), dateOf(old.bytes(LIST))], [T + 1000, T + 360_000]);
    assert.equal(alone.w.state.logs.find((l) => l.event === "lean_solved").stored, data.info.dbSolved + data.info.ledgerOnly);
  }
});

test("in the minute job while the merges get nowhere: the statistics one minute, the list the next, each dated by what it read", async () => {
  const x = await world(SMALL);
  assert.deepEqual(await x.run(), ALL); // (every copy is there, dated T)
  const first = Buffer.from(x.bytes(LIST));
  for (const k of LISTS) redate(x, k, T + 1000);
  await x.later(2);
  assert.deepEqual(await x.cutRun(), ["ledger-merged-stats"]);
  assert.deepEqual([x.said("lean_stats"), x.said()], [[["made", "ok"]], []], "one lean step a run: the statistics first");
  await x.later(1);
  assert.deepEqual(await x.cutRun(), ["ledger-merged-solved:c1"]);
  assert.deepEqual([x.said("lean_stats"), x.said()], [[["kept", "newer_copy"]], [["made", "ok"]]]);
  assert.deepEqual(x.w.state.puts.filter(written), [MARK, LIST]);
  assert.ok(x.ctl.trace.indexOf("LOG lean_solved made ok") < x.ctl.trace.findIndex((l) => l.includes("active_ids")), "stored before the merges begin");
  same(undated(x.bytes(LIST)), undated(first), "the same rows");
  // (both dated by the lists they were read from; the statistics are not made from the list, lib/db.ts statsFromList, though it is the newer)
  assert.deepEqual([dateOf(x.bytes(LIST)), dateOf(x.bytes(STATS))], [T + 1000, T + 1000]);
  await x.later(1);
  assert.deepEqual(await x.cutRun(), []);
  assert.deepEqual([x.said("lean_stats"), x.said()], [[["kept", "newer_copy"]], [["kept", "newer_copy"]]]);
  assert.deepEqual(x.w.state.puts.filter(written), []);
  // once the stored lists are past their time, each is asked of the database: the statistics after 5 minutes, the list after 10
  await x.later(9);
  const began = x.w.state.now;
  assert.deepEqual(await x.cutRun(), ["ledger-merged-stats"]);
  assert.deepEqual([x.said("lean_stats"), x.said()], [[["made", "ok"]], []]);
  await x.later(1);
  assert.deepEqual(await x.cutRun(), ["ledger-merged-solved:c1"]);
  assert.deepEqual([x.said("lean_stats"), x.said()], [[], [["made", "ok"]]], "the statistics are a minute old: the run is the list's");
  assert.deepEqual([dateOf(x.bytes(STATS)), dateOf(x.bytes(LIST))], [began, began + 60_000]);
  same(undated(x.bytes(LIST)), undated(first), "the same rows");
  await x.later(1);
  assert.deepEqual(await x.cutRun(), []);
  assert.deepEqual([x.said("lean_stats"), x.said()], [[["kept", "lists_wait"]], []]);
  await x.later(1);
  assert.deepEqual(await x.cutRun(), []);
  assert.deepEqual([x.said("lean_stats"), x.said()], [[["kept", "lists_wait"]], [["kept", "lists_wait"]]]);
  assert.ok(!x.ctl.trace.slice(0, x.ctl.trace.findIndex((l) => l.includes("active_ids"))).some((l) => l.startsWith("db ")), "nothing is asked of the database meanwhile");
});

/** A world in which every copy was made `minutes` ago (by the merges, in a run with both switches), and a fresh isolate on it. */
async function second(minutes = 11, vars = ON) {
  const x = await world(SMALL, { vars });
  assert.deepEqual(await x.run(), ALL);
  const first = Buffer.from(x.bytes(LIST));
  await x.later(minutes);
  return { ...x, first };
}

test("no stored list at all (it expired): made from the database within two runs while the merges get nowhere; a visitor's isolate then reads it and builds nothing", async () => {
  const x = await world(SMALL);
  const id = json(SMALL.db.get("solved_compact?{}"))[0][0];
  /** What a visitor's isolate does for /api/solved and /api/problems/<id> (their readers of the list), and what it read for it. */
  const visit = async () => {
    x.w.colo.clear(); x.ctl.trace.length = 0;
    installWorld(x.w);
    const lib = await import(`../lib/db.ts?s=${++isolates}`);
    const near = await lib.getSolvedNearKept(id), whole = await lib.getSolvedWholeKept();
    await settle();
    return { near, whole, built: x.ctl.trace.filter((l) => l === "db solved_compact" || l.startsWith("kv.get ledger:")) };
  };
  assert.equal(x.bytes(LIST), undefined);
  // the minute job: the statistics first, the list in the next run, from the database, though the merges get nowhere
  await x.later(1);
  assert.deepEqual(await x.cutRun(), ["ledger-merged-stats"]);
  assert.equal(x.bytes(LIST), undefined);
  await x.later(1);
  const began = x.w.state.now;
  assert.deepEqual(await x.cutRun(), ["ledger-merged-solved:c1"]);
  assert.deepEqual(x.said(), [["made", "ok"]]);
  assert.equal(x.w.state.logs.find((l) => l.event === "lean_solved").stored, 0);
  assert.equal(dateOf(x.bytes(LIST)), began);
  const list = json(x.bytes(LIST)).value;
  assert.equal(list.length, SMALL.info.dbSolved + SMALL.info.ledgerOnly);
  // the same rows as the merges make on the same stores
  const old = await world(SMALL, { vars: { LEAN_STATS: "1" } });
  await old.run();
  same(undated(x.bytes(LIST)), undated(old.bytes(LIST)), "the same rows");
  // a visitor's isolate, a minute later and six minutes later (the copy is then past its five minutes, and still the one read)
  for (const minutes of [1, 5]) {
    await x.later(minutes);
    const got = await visit();
    assert.deepEqual(got.built, [], `after ${minutes} min: nothing is built`);
    assert.ok(got.near.rows.length > 0 && got.near.rows.every((r) => r.problem_id === id || r.problem_id.startsWith(id)), "its rows near one problem");
    assert.equal(got.near.unread, false);
    assert.equal(got.whole?.length ?? got.whole?.rows?.length, list.length);
    // (the date a reader gives: none while the copy is under five minutes old, then the copy's own)
    assert.equal(got.near.at, minutes === 1 ? null : began);
  }
});

test("a read that fails or is cut, an empty list, a list with fewer rows, a copy that is no older: nothing is published, the last copy stays", async () => {
  const shard = [...SMALL.kv.keys()].filter((k) => /^ledger:v1:s\d+$/.test(k)).at(-2);
  const cases = [
    ["the list of steps: the database does not answer", (x) => { x.ctl.op = (l) => (l === "db steps_compact" ? 503 : null); }, "read_failed"],
    ["the list of steps: the answer stops half way", (x) => { x.ctl.op = (l) => (l === "db steps_compact" ? "half" : null); }, "read_failed"],
    ["the list of steps is empty", (x) => { x.w.db.set("steps_compact?{}", text([])); }, "no_steps"],
    ["the solved list: the database does not answer", (x) => { x.ctl.op = (l) => (l === "db solved_compact" ? 503 : null); }, "read_failed"],
    ["the solved list: the answer stops half way", (x) => { x.ctl.op = (l) => (l === "db solved_compact" ? "half" : null); }, "read_failed"],
    ["the solved list: the connection is lost", (x) => { x.ctl.op = (l) => (l === "db solved_compact" ? "cut" : null); }, "read_failed"],
    ["the solved list is empty", (x) => { x.w.db.set("solved_compact?{}", text([])); }, "no_solved"],
    ["a listed shard of the ledger is not there", (x) => forget(x, shard), "read_failed"],
    ["a shard of the ledger comes cut", (x) => { x.ctl.op = (l) => (l === `kv.get ${shard}` ? "half" : null); }, "read_failed"],
    ["the ledger is empty", (x) => { for (const k of [...x.w.kv.keys()]) if (k.startsWith("ledger:")) x.w.kv.delete(k); }, "no_ledger"],
    ["the stored copy cannot be read to its end", (x) => { let n = 0; x.ctl.op = (l) => (l === `kv.get ${LIST}` && ++n === 2 ? "half" : null); }, "stored_unread"],
    ["the stored copy is as new as what would be made", (x) => redate(x, LIST, x.w.state.now), "newer_copy"],
    ["the copy cannot be written", (x) => { x.ctl.op = (l) => { if (l === `kv.put ${LIST}`) throw new Error("KV is down"); return null; }; }, "not_stored"],
  ];
  for (const [name, breakIt, why] of cases) {
    const x = await second();
    forget(x, LISTS[0], LISTS[1]); // (no stored list within its time: both are asked of the database)
    breakIt(x);
    const kept = Buffer.from(x.bytes(LIST));
    assert.equal(await x.lean(), "kept", name);
    assert.deepEqual(x.said(), [["kept", why]], name);
    same(x.bytes(LIST), kept, name);
    assert.ok(!x.w.state.puts.includes(LIST) || why === "not_stored", `${name}: no write of the copy`);
    assert.ok(![...x.w.colo.keys()].some((u) => u.includes("ledger-merged-solved")) || why === "not_stored", `${name}: nor in the data centre`);
  }
  // fewer rows: the database's list has lost rows that nothing else holds
  const dbOnly = Array.from({ length: 3 }, (_, i) => [`only-the-database-${i}`, "h", null, null, 0, `s:${i + 1}`, 2, new Date(T - 86_400_000).toISOString()]);
  const y = await world(SMALL);
  y.w.db.set("solved_compact?{}", text([...json(SMALL.db.get("solved_compact?{}")), ...dbOnly]));
  assert.deepEqual(await y.run(), ALL);
  const full = Buffer.from(y.bytes(LIST));
  assert.equal(json(full).value.length, SMALL.info.dbSolved + SMALL.info.ledgerOnly + 3);
  await y.later(11);
  forget(y, LISTS[0], LISTS[1]);
  y.w.db.set("solved_compact?{}", SMALL.db.get("solved_compact?{}"));
  assert.equal(await y.lean(), "kept");
  assert.deepEqual(y.said(), [["kept", "fewer_rows"]]);
  same(y.bytes(LIST), full, "the database lost rows");
  assert.ok(!y.w.state.puts.includes(LIST));
  // (a row the database lost that the ledger holds is still in the list, from the ledger: nothing is missing, and it is made)
  const z = await second();
  forget(z, LISTS[0], LISTS[1]);
  z.w.db.set("solved_compact?{}", text(json(SMALL.db.get("solved_compact?{}")).slice(3)));
  assert.equal(await z.lean(), "made");
  assert.equal(json(z.bytes(LIST)).value.length, json(z.first).value.length);
  // fewer rows in the ledger's part: a shard that lost entries the database does not have
  const x = await second();
  forget(x, LISTS[0], LISTS[1]);
  const extras = new Set(json(x.first).value.slice().map((r) => r[0]));
  for (const r of json(SMALL.db.get("solved_compact?{}"))) extras.delete(r[0]);
  let cut = 0;
  for (const [k, b] of x.w.kv) {
    if (!/^ledger:v1:[bs]\d+$/.test(k)) continue;
    const s = json(b), list = s.list.filter((e) => !(e.kind === "proof" && extras.has(e.id)));
    cut += s.list.length - list.length;
    x.w.kv.set(k, text({ ...s, list }));
  }
  assert.ok(cut > 10);
  assert.equal(await x.lean(), "kept");
  assert.deepEqual(x.said(), [["kept", "fewer_rows"]]);
  same(x.bytes(LIST), x.first, "the ledger lost entries");
});

test("its date is never later than what it was read from, and a list is asked of the database only every ten minutes", async () => {
  // two minutes after a copy, no stored list within its time: it waits
  let x = await second(2);
  forget(x, LISTS[0], LISTS[1]);
  assert.equal(await x.lean(), "kept");
  assert.deepEqual(x.said(), [["kept", "lists_wait"]]);
  assert.ok(!x.ctl.trace.some((l) => l.startsWith("db ")), "nothing is asked of the database");
  // stored lists that are no newer than the copy: nothing to make, and nothing large is read
  x = await second(2);
  assert.equal(await x.lean(), "kept");
  assert.deepEqual(x.said(), [["kept", "newer_copy"]]);
  assert.ok(!x.ctl.trace.some((l) => l.startsWith("db ") || l.startsWith("kv.get ledger:")), x.ctl.trace.join());
  // one stored list newer and one from the database: dated by the stored one; both from the database: by the moment it began,
  // though the clock moves while it reads and writes
  for (const [lists, at] of [[[LISTS[0]], (now) => now - 300_000], [[], (now) => now]]) {
    x = await second(11);
    const now = x.w.state.now;
    forget(x, LISTS[0], LISTS[1]);
    for (const k of lists) { x.w.kv.set(k, Buffer.from(SMALL.db.get("steps_compact?{}"))); x.w.kv.set(k, Buffer.concat([Buffer.from(`{"at":${now - 300_000},"value":`), x.bytes(k), Buffer.from("}")])); }
    x.w.state.tick = 7;
    assert.equal(await x.lean(), "made");
    assert.equal(dateOf(x.bytes(LIST)), at(now));
    assert.ok(x.w.state.now > now, "the clock moved");
    same(undated(x.bytes(LIST)), undated(x.first), "the same rows");
  }
});

test("one attempt every five minutes at most, whatever became of the last one; without the mark nothing is read", async () => {
  const large = (x) => x.ctl.trace.filter((l) => l.startsWith("db ") || l.startsWith("kv.get ledger:"));
  const x = await second();
  forget(x, LISTS[0], LISTS[1]);
  // an attempt that fails (the same for one that ends without a word: the mark is stored before anything large is read)
  x.ctl.op = (l) => (l === "db solved_compact" ? 503 : null);
  assert.equal(await x.lean(), "kept");
  assert.deepEqual(x.said(), [["kept", "read_failed"]]);
  assert.ok(x.ctl.trace.indexOf(`kv.put ${MARK}`) >= 0 && x.ctl.trace.indexOf(`kv.put ${MARK}`) < x.ctl.trace.findIndex((l) => l.startsWith("db ") || l.startsWith("kv.get ledger:")), "the mark comes first");
  x.ctl.op = () => null;
  // the next minutes, in fresh isolates: nothing is read, though the database now answers
  for (const minutes of [1, 2, 1]) {
    await x.later(minutes);
    assert.equal(await x.lean(), "kept");
    assert.deepEqual(x.said(), [["kept", "tried_lately"]]);
    assert.deepEqual(large(x), []);
  }
  // five minutes after the attempt: once more, and it is made
  await x.later(1);
  assert.equal(await x.lean(), "made");
  same(undated(x.bytes(LIST)), undated(x.first), "the same rows");
  // the mark cannot be read, or cannot be stored: nothing is read and the copy stays
  for (const label of [`kv.get ${MARK}`, `kv.put ${MARK}`]) {
    const y = await second();
    forget(y, LISTS[0], LISTS[1]);
    y.ctl.op = (l) => { if (l === label) throw new Error("KV is down"); return null; };
    assert.equal(await y.lean(), "kept");
    assert.deepEqual(y.said(), [["kept", "no_mark"]]);
    assert.deepEqual(large(y), []);
    same(y.bytes(LIST), y.first, "not written");
  }
});

test("what it was not written for is left to the merges, and the switch decides alone", async () => {
  // a row of the solved list without points: today's path
  let x = await second();
  forget(x, LISTS[0], LISTS[1]);
  const rows = json(SMALL.db.get("solved_compact?{}"));
  rows[5] = [...rows[5].slice(0, 6), null, rows[5][7]];
  x.w.db.set("solved_compact?{}", text(rows));
  assert.equal(await x.lean(), "fallback");
  assert.deepEqual(x.said(), [["fallback", "solved_row"]]);
  same(x.bytes(LIST), x.first, "not written");
  for (const l of x.w.state.logs) if (l.event === "lean_solved") assert.ok(Object.values(l).every((v) => typeof v === "number" || /^[a-z_]+$/.test(v)), JSON.stringify(l));
  // (and it is not tried again for ten minutes in that isolate)
  assert.equal(await x.lean(), "fallback");
  assert.deepEqual(x.said().at(-1), ["fallback", "unfit_lately"]);
  // the settings it does not apply under
  for (const [vars, why] of [[{ ...ON, LIVE_COPY: "0" }, "live_copy_off"], [{ ...ON, SPLIT_CLOSE: "list" }, "split_close"]]) {
    x = await world(SMALL, { vars });
    assert.equal(await x.lean(), "fallback");
    assert.deepEqual(x.said(), [["fallback", why]]);
    assert.deepEqual(x.w.state.puts, []);
  }
  // the switch: anything but "1" and the minute job never runs the lean list, in the very runs in which "1" makes it (the test above)
  for (const v of ["1", "0", undefined, "true", "yes", " 1", 1, ""]) {
    x = await world(SMALL, { vars: { LEAN_STATS: "1", ...(v === undefined ? {} : { LEAN_SOLVED: v }) } });
    assert.deepEqual(await x.run(), ALL);
    const first = Buffer.from(x.bytes(LIST)), all = [];
    for (const k of LISTS) redate(x, k, T + 1000);
    for (const minutes of [2, 1, 1, 9, 1, 1]) { await x.later(minutes); await x.cutRun(); all.push(...x.said()); }
    if (v === "1") { assert.deepEqual(all.filter(([how]) => how === "made").length, 2); continue; }
    assert.deepEqual(all, [], String(v));
    same(x.bytes(LIST), first, `${v}: the list is the merges' last one`);
    assert.ok(!x.w.state.logs.some((l) => l.event === "lean_solved"));
  }
});

test("with the switch on, the merges never store their list over one that is as new or newer, and date theirs by what they read", async () => {
  // a newer list is stored (as the lean way would have left it); the lists the merges read are older than it
  // (four minutes later: an odd minute, which is the merges' and not statsFromList's)
  const [on, off] = [await second(4), await second(4, { LEAN_STATS: "1" })];
  for (const x of [on, off]) redate(x, LIST, T + 60_000);
  const newer = Buffer.from(on.bytes(LIST));
  const [a, b] = [await on.run(), await off.run()];
  assert.ok(!a.includes("ledger-merged-solved:c1") && !a.includes("live-copy:v1") && !a.includes("badge-copy:v1"), a.join());
  same(on.bytes(LIST), newer, "the newer list stays");
  assert.deepEqual(on.said(), [["kept", "newer_copy"]]);
  assert.ok(b.includes("ledger-merged-solved:c1"), "without the switch: as before");
  assert.equal(dateOf(off.bytes(LIST)), T + 240_000);
  // when theirs is the newer one, it is stored under the date of what it was read from
  const x = await second(3);
  for (const k of LISTS) redate(x, k, T + 90_000);
  // (the statistics' lean step takes this run, so the lean list is not made in it: the date is the merges' own)
  const keys = await x.run();
  assert.ok(keys.includes("ledger-merged-solved:c1"));
  assert.equal(dateOf(x.bytes(LIST)), T + 90_000);
});

test("at production's size: the same bytes as the merges, under a 96 MB heap where the merges cannot run", { timeout: 900_000 }, async () => {
  const scale = Number(process.env.LEAN_STATS_SCALE ?? 1), dir = fs.mkdtempSync(path.join(os.tmpdir(), "lean-solved-"));
  const helper = new URL("./lean_stats_world.mjs", import.meta.url).pathname;
  const node = (flags, ...args) => spawnSync(process.execPath, ["--expose-gc", "--experimental-strip-types", "--no-warnings", ...flags, helper, ...args], { encoding: "utf8", maxBuffer: 1 << 26 });
  const lines = (r) => r.stdout.split("\n").filter(Boolean).map((l) => JSON.parse(l));
  try {
    const made = node([], "gen", dir, String(scale), "1");
    assert.equal(made.status, 0, made.stderr.slice(-400));
    const info = JSON.parse(made.stdout);
    // the merges alone, with all the memory they want
    const old = node([], "run", dir, JSON.stringify({ vars: { LEAN_STATS: "0" }, measure: false }));
    assert.equal(old.status, 0, old.stderr.slice(-400));
    const want = lines(old).at(-1);
    assert.equal(want.keys.length, 9);
    // the lean list alone, under 96 MB of heap
    const lean = node(["--max-old-space-size=96"], "run", dir, JSON.stringify({ vars: ON, only: "solved" }));
    assert.equal(lean.status, 0, lean.stderr.slice(-400));
    const got = lines(lean).at(-1);
    assert.deepEqual(got.keys, ["made"]);
    assert.deepEqual(got.puts, [MARK, LIST]);
    assert.equal(got.digest[LIST], want.digest[LIST]);
    assert.deepEqual([got.logs[0].entries, got.logs[0].solved, got.logs[0].extras], [info.entries, info.dbSolved, info.ledgerOnly]);
    // what it holds at most, heap and bytes outside it together (the modules alone are 9 MB of it; the list's text is 15 MB, twice while it is put together)
    assert.ok(got.peakMB < 60, `peak ${got.peakMB} MB (heap ${got.peakHeapMB}, outside ${got.peakOutsideMB}) at ${got.peakAt}`);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
