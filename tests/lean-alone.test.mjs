// (LEAN_ALONE) The minute job where every other copy has a writer of its own (lib/db.ts leanAlone): the solved list the lean way, the
// statistics from that same fold, and NO full merges after them (they read both lists whole, then the whole ledger, and ended every
// run out of memory).
//  - The list and the statistics are, byte for byte, what the two lean steps make on their own from the same inputs.
//  - One fold a run at most, every third minute; a run in between reads nothing large.
//  - A fold that fails publishes nothing and starts no merges; the statistics then take their own lean step, as before.
//  - After a failed read the next run tries again at once, and only once: a database that is down is not asked every minute.
//  - The small copy of /live and of the home page's two figures comes from that same fold: the very text the page's own maker
//    gives from the stored list, with the list's date, every third fold, and never without the list it was counted from.
//  - Nothing is dated later than what it was read from.
//  - The switch decides, and only with the other switches it needs: otherwise the job is the one it was.
//  - At production's size (SYNTHETIC, tests/lean_stats_world.mjs) the whole minute job runs under a 96 MB heap.
// Run: node --experimental-strip-types --no-warnings --test tests/lean-alone.test.mjs   (Node 22.6+; about 1 minute, 1 GB.
//      LEAN_STATS_SCALE=0.1 makes the last test ten times smaller)
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import { generate, install, installWorld, makeWorld, settle, written } from "./lean_stats_world.mjs";

install();
const LIST = "json1:ledger-merged-solved:c1", INDEX = `${LIST}:parts`, STATS = "json1:ledger-merged-stats", MARK = "lean-solved:tried";
const LIVE = "json1:live-copy:v1", AGAIN = "lean-solved:again", MADE = ["ledger-merged-solved:c1", "ledger-merged-stats"], WITH_LIVE = [...MADE, "live-copy:v1"];
const ON = { LEAN_STATS: "1", LEAN_SOLVED: "1", LIST_PARTS: "1" }, ALONE = { ...ON, LEAN_ALONE: "1" };
const SMALL = await generate(0.02, 1); // (4,300 entries)
const T = SMALL.info.T1 + 660_000;
let isolates = 0;
/** A world of its own over a copy of these stores, and one fresh isolate on it. ctl.op decides what each read and write does. */
async function world(data, { vars = ALONE, now = T } = {}) {
  const ctl = { op: () => null, trace: [] };
  const w = makeWorld({ kv: new Map(data.kv), db: new Map(data.db), info: data.info }, { now, vars, op: (label, state) => { ctl.trace.push(label); return ctl.op(label, state); } });
  installWorld(w);
  let lib = await import(`../lib/db.ts?a=${++isolates}`);
  const call = (what) => async () => { installWorld(w); const r = await lib[what](); await settle(); return r; };
  /** Later, in a fresh isolate of another data centre. */
  const later = async (minutes) => { w.state.now += minutes * 60_000; w.colo.clear(); lib = await import(`../lib/db.ts?a=${++isolates}`); w.state.puts.length = 0; w.state.logs.length = 0; ctl.trace.length = 0; };
  const said = (event = "lean_solved") => w.state.logs.filter((l) => l.event === event).map((l) => [l.outcome, l.why]);
  return { w, ctl, run: call("renewLedgerMerges"), list: call("leanSolvedCopy"), stats: call("leanStatsCopy"), page: call("getLiveCopy"), later, said, bytes: (k) => w.kv.get(k) };
}
const same = (a, b, what) => assert.ok(a && b && Buffer.compare(a, b) === 0, `${what}: ${a?.length} and ${b?.length} bytes`);
const dateOf = (b) => Number(/^\{"at":(\d+)/.exec(b.subarray(0, 40).toString("latin1"))[1]);
/** The keys of the list as it is stored in parts: the parts of one date, and their index. */
const partsOf = (x) => [...x.w.kv.keys()].filter((k) => k.startsWith(`${LIST}:part:`)).sort((a, b) => Number(a.split(".").at(-1)) - Number(b.split(".").at(-1)));
/** What a run wrote, but the desk's floor (lib/db.ts keepFloor: a copy of the statistics, whatever the run does next). */
const wrote = (x) => x.w.state.puts.filter((k) => written(k) && k !== "json1:desk-solved-floor");
/** Whether a run got as far as the full merges: their first read is the database's active ids, then the boards. */
const merges = (x) => x.ctl.trace.some((l) => l.includes("active_ids") || l.includes("leaderboard2"));
const large = (x) => x.ctl.trace.filter((l) => l.startsWith("db ") || l.startsWith("kv.get ledger:"));
const ALL = ["ledger-merged-stats", "ledger-active-ids", "ledger-merged-solved:c1", "live-copy:v1", "ledger-merged-lb2:", "badge-copy:v1", "ledger-merged-lb2:1440", "ledger-merged-lb2:60", "ledger-merged-lb2:10"];

test("one fold makes the list and the statistics, byte for byte what the two lean steps make on their own, and no merges follow", async () => {
  const x = await world(SMALL);
  assert.deepEqual(await x.run(), WITH_LIVE);
  assert.deepEqual([x.said(), x.said("lean_stats")], [[["made", "ok"]], [["made", "ok"]]]);
  assert.equal(merges(x), false, "the full merges are not started");
  // each list asked of the database once, each shard of the ledger read once
  assert.deepEqual(x.ctl.trace.filter((l) => l.startsWith("db ")), ["db steps_compact", "db solved_compact", "db stats"]);
  const shards = x.ctl.trace.filter((l) => /^kv\.get ledger:v1:[bs]\d/.test(l));
  assert.ok(shards.length > 0 && new Set(shards).size === shards.length, "no shard read twice");
  const puts = wrote(x);
  assert.deepEqual([puts[0], ...puts.slice(-4)], [MARK, LIST, "v1:stats?{}", STATS, LIVE]);
  assert.ok(puts.indexOf(INDEX) > 0 && puts.slice(1, puts.indexOf(INDEX)).every((k) => k.startsWith(`${LIST}:part:`)), "the parts, then their index");
  assert.deepEqual([dateOf(x.bytes(LIST)), dateOf(x.bytes(INDEX)), dateOf(x.bytes(STATS)), dateOf(x.bytes(LIVE))], [T, T, T, T]);
  // the two lean steps, each alone in a world of its own, at the same moment
  const a = await world(SMALL, { vars: ON }), b = await world(SMALL, { vars: ON });
  assert.equal(await a.list(), "made");
  assert.equal(await b.stats(), "made");
  same(x.bytes(LIST), a.bytes(LIST), "the list");
  // (a part's key carries a name of its own making: the parts in their order, and the index without the keys)
  const index = (w) => { const v = JSON.parse(w.bytes(INDEX).toString("utf8")); return { ...v, value: { ...v.value, gen: null, parts: v.value.parts.map(({ k, ...rest }) => rest) } }; };
  assert.deepEqual(index(x), index(a), "the index of its parts");
  const [mine, theirs] = [partsOf(x), partsOf(a)];
  assert.ok(mine.length > 0 && mine.length === theirs.length);
  mine.forEach((k, i) => same(x.bytes(k), a.bytes(theirs[i]), `part ${i}`));
  same(x.bytes(STATS), b.bytes(STATS), "the statistics");
});

test("every third minute: a run in between reads nothing large, and a fresh isolate takes each turn", async () => {
  const x = await world(SMALL);
  await x.run();
  const made = [];
  for (let minute = 1; minute <= 7; minute++) {
    await x.later(1);
    const keys = await x.run();
    assert.equal(merges(x), false);
    if (!keys.length) assert.deepEqual(large(x), [], `minute ${minute}: nothing large is read`);
    else assert.deepEqual([keys, dateOf(x.bytes(LIST)), dateOf(x.bytes(STATS))], [MADE, x.w.state.now, x.w.state.now]);
    made.push(keys.length);
    assert.ok(x.w.state.now - dateOf(x.bytes(STATS)) <= 180_000 && x.w.state.now - dateOf(x.bytes(LIST)) <= 180_000, "never over three minutes old after a run");
  }
  assert.deepEqual(made, [0, 0, 2, 0, 0, 2, 0]);
});

const shardsFail = (l) => { if (/^kv\.get ledger:v1:[bs]\d/.test(l)) throw new Error("KV GET failed"); return null; };
const again = (x) => x.w.state.logs.filter((l) => l.event === "lean_solved").map((l) => l.again ?? 0);

test("a fold that fails publishes nothing and starts no merges; the next run tries once more; then the statistics take their own step, and the fold its next turn", async () => {
  const x = await world(SMALL);
  await x.run();
  const list = Buffer.from(x.bytes(LIST)), index = Buffer.from(x.bytes(INDEX)), stats = Buffer.from(x.bytes(STATS)), live = Buffer.from(x.bytes(LIVE));
  const kept = () => { same(x.bytes(LIST), list, "the list"); same(x.bytes(INDEX), index, "its index"); same(x.bytes(LIVE), live, "the small copy"); };
  await x.later(3);
  // a shard of the ledger cannot be read
  let n = 0;
  x.ctl.op = (l) => { if (/^kv\.get ledger:v1:[bs]\d/.test(l) && ++n === 3) throw new Error("KV GET failed"); return null; };
  assert.deepEqual(await x.run(), []);
  assert.deepEqual([x.said(), again(x), x.said("lean_stats")], [[["kept", "read_failed"]], [1], []], "no second fold in the run that tried; the next run may");
  assert.equal(merges(x), false);
  assert.deepEqual(wrote(x), [MARK, AGAIN, MARK]);
  kept(); same(x.bytes(STATS), stats, "the statistics");
  // a minute later the fold is tried again, not left to its turn two minutes on; it fails again, and that is all: no third try in a row
  await x.later(1);
  n = 0;
  assert.deepEqual(await x.run(), []);
  x.ctl.op = () => null;
  assert.deepEqual([x.said(), again(x), x.said("lean_stats")], [[["kept", "read_failed"]], [0], []]);
  assert.deepEqual(wrote(x), [MARK]);
  kept(); same(x.bytes(STATS), stats, "the statistics");
  // at 5 minutes the statistics are made by their own lean step, from the database; the list waits for its turn
  await x.later(1);
  assert.deepEqual(await x.run(), ["ledger-merged-stats"]);
  assert.deepEqual([x.said(), x.said("lean_stats")], [[["kept", "tried_lately"]], [["made", "ok"]]]);
  assert.equal(merges(x), false);
  assert.equal(dateOf(x.bytes(STATS)), x.w.state.now);
  kept();
  await x.later(1);
  assert.deepEqual(await x.run(), []);
  assert.deepEqual([x.said(), large(x)], [[["kept", "tried_lately"]], []]);
  // and the fold has its next turn, two and a half minutes after its last try
  await x.later(1);
  assert.deepEqual(await x.run(), MADE);
  assert.deepEqual([dateOf(x.bytes(LIST)), dateOf(x.bytes(STATS))], [x.w.state.now, x.w.state.now]);
  same(x.bytes(LIVE), live, "the small copy: 7 minutes old, not made again");
});

test("one failed read costs one minute, not three: the list is 4 minutes old at most; a store that stays down is tried once more every ten minutes", async () => {
  const x = await world(SMALL);
  await x.run();
  await x.later(3);
  x.ctl.op = shardsFail;
  assert.deepEqual(await x.run(), []);
  x.ctl.op = () => null;
  await x.later(1);
  assert.equal(x.w.state.now - dateOf(x.bytes(LIST)), 240_000);
  assert.deepEqual(await x.run(), MADE);
  assert.deepEqual([x.said(), again(x), dateOf(x.bytes(LIST)), dateOf(x.bytes(STATS))], [[["made", "ok"]], [0], x.w.state.now, x.w.state.now]);
  // down for a quarter of an hour: which runs read the lists (their mark is the first thing written), and which were let through early
  const y = await world(SMALL);
  await y.run();
  const list = Buffer.from(y.bytes(LIST)), tried = [], early = [];
  y.ctl.op = shardsFail;
  for (let minute = 1; minute <= 17; minute++) {
    await y.later(1);
    await y.run();
    if (wrote(y)[0] === MARK) tried.push(minute);
    if (again(y)[0]) early.push(minute);
    assert.equal(merges(y), false);
  }
  assert.deepEqual([tried, early], [[3, 4, 7, 10, 13, 14, 17], [3, 13]]);
  same(y.bytes(LIST), list, "the list");
  // it answers again: the next turn makes everything, the small copy too (it is 20 minutes old)
  y.ctl.op = () => null;
  await y.later(3);
  assert.deepEqual(await y.run(), WITH_LIVE);
});

test("the small copy of /live and the home page: the text the page's own maker gives from the stored list, with the list's date, every third fold", async () => {
  const x = await world(SMALL);
  assert.deepEqual(await x.run(), WITH_LIVE);
  const mine = Buffer.from(x.bytes(LIVE)), copy = JSON.parse(mine.toString("utf8"));
  assert.deepEqual([copy.at, copy.value.at], [T, T], "dated as the list it was counted from");
  const count = (o) => Object.values(o).reduce((a, b) => a + b, 0), rows = JSON.parse(x.bytes(LIST).toString("utf8")).value;
  assert.ok(count(copy.value.day) > 0 && count(copy.value.days) > count(copy.value.day) && copy.value.people.length > 10 && copy.value.models.length > 0, "figures in it");
  assert.equal(count(copy.value.days), rows.filter((r) => r[7].slice(0, 10) >= new Date(T - 120 * 86_400_000).toISOString().slice(0, 10)).length);
  // what a page makes when there is none (lib/db.ts getLiveCopy: the stored list read back and parsed a few rows at a time), in a fresh isolate
  x.w.kv.delete(LIVE);
  await x.later(0);
  assert.equal((await x.page()).at, T);
  same(x.bytes(LIVE), mine, "the small copy");
  // every third fold: the stored one must be 8 minutes old; in between it is neither counted nor written
  const made = [];
  let last = mine;
  for (let minute = 1; minute <= 10; minute++) {
    await x.later(1);
    const keys = await x.run();
    if (keys.includes("live-copy:v1")) { made.push(minute); assert.deepEqual([keys, dateOf(x.bytes(LIVE)), dateOf(x.bytes(LIST))], [WITH_LIVE, x.w.state.now, x.w.state.now]); last = Buffer.from(x.bytes(LIVE)); }
    else assert.ok(!wrote(x).includes(LIVE) && Buffer.compare(x.bytes(LIVE), last) === 0, `minute ${minute}: neither counted nor written`);
    assert.ok(x.w.state.now - dateOf(x.bytes(LIVE)) <= 540_000, "never over 9 minutes old after a run: the home page keeps its figures 20");
  }
  assert.deepEqual(made, [9]);
  // (the list it was counted from is still the stored one: the next fold is two minutes away)
  const second = last;
  assert.ok(Buffer.compare(second, mine) !== 0);
  x.w.kv.delete(LIVE);
  await x.later(0);
  await x.page();
  same(x.bytes(LIVE), second, "the small copy, a second time");
});

test("the small copy never without its list, and never at the list's cost: a read that fails, a row its reader refuses", async () => {
  // no copy yet, and the fold fails: none is stored
  const x = await world(SMALL);
  x.ctl.op = shardsFail;
  assert.deepEqual(await x.run(), []);
  assert.equal(x.bytes(LIVE), undefined);
  x.ctl.op = () => null;
  await x.later(1);
  assert.deepEqual(await x.run(), WITH_LIVE);
  // a model that is not text: the page's own maker throws on that list, and so does this one; the list and the statistics are made
  const y = await world(SMALL), rows = JSON.parse(y.w.db.get("solved_compact?{}").toString("utf8"));
  rows[5][3] = 7;
  y.w.db.set("solved_compact?{}", Buffer.from(JSON.stringify(rows)));
  assert.deepEqual(await y.run(), MADE);
  assert.deepEqual([y.said(), y.said("lean_stats"), y.bytes(LIVE)], [[["made", "ok"]], [["made", "ok"]], undefined]);
  await y.later(0);
  assert.equal(await y.page(), null, "as a page finds it: no copy from such a list");
});

test("a list that is cut, or has fewer rows than the one stored, gives neither a list nor statistics", async () => {
  const x = await world(SMALL);
  // (40 rows that only the database has: without them the list made is shorter than the one stored)
  const rows = JSON.parse(x.w.db.get("solved_compact?{}").toString("utf8")), more = rows.slice(0, 40).map((r, i) => [`nobody-${i}`, ...r.slice(1)]);
  x.w.db.set("solved_compact?{}", Buffer.from(JSON.stringify([...rows, ...more])));
  await x.run();
  const list = Buffer.from(x.bytes(LIST)), stats = Buffer.from(x.bytes(STATS));
  await x.later(3);
  x.ctl.op = (l) => (l === "db solved_compact" ? "half" : null);
  assert.deepEqual(await x.run(), []);
  x.ctl.op = () => null;
  assert.deepEqual([x.said(), x.said("lean_stats")], [[["kept", "read_failed"]], []]);
  await x.later(3);
  // the database gives a list without those 40 rows: whole, and shorter than the one stored
  x.w.db.set("solved_compact?{}", Buffer.from(JSON.stringify(rows)));
  assert.deepEqual(await x.run(), []);
  assert.deepEqual([x.said(), x.said("lean_stats")], [[["kept", "fewer_rows"]], []], "no statistics from a list that was refused");
  assert.equal(merges(x), false);
  same(x.bytes(LIST), list, "the list"); same(x.bytes(STATS), stats, "the statistics");
});

test("never dated later than what it was read from: a stored list under a minute old is read, an older one is not", async () => {
  const copy = (x, fn, at) => x.w.kv.set(`v1:${fn}?{}`, Buffer.concat([Buffer.from(`{"at":${at},"value":`), x.w.db.get(`${fn}?{}`), Buffer.from("}")]));
  const x = await world(SMALL);
  copy(x, "steps_compact", T - 30_000);
  copy(x, "solved_compact", T - 90_000);
  assert.deepEqual(await x.run(), WITH_LIVE);
  assert.deepEqual(x.ctl.trace.filter((l) => l.startsWith("db ")), ["db solved_compact", "db stats"], "the steps from their copy, the solved list from the database");
  assert.deepEqual([dateOf(x.bytes(LIST)), dateOf(x.bytes(STATS)), dateOf(x.bytes(LIVE))], [T - 30_000, T - 30_000, T - 30_000]);
  // the database's statistics from a copy that is older still: the statistics are dated by it, the list is not
  const y = await world(SMALL);
  copy(y, "stats", T - 45_000);
  assert.deepEqual(await y.run(), WITH_LIVE);
  assert.deepEqual([dateOf(y.bytes(LIST)), dateOf(y.bytes(STATS)), dateOf(y.bytes(LIVE))], [T, T - 45_000, T]);
});

test("the switch decides, and only with the switches it needs: otherwise the minute job is the one it was", async () => {
  for (const vars of [ON, { ...ALONE, LEAN_ALONE: "0" }, { ...ALONE, LIST_PARTS: "0" }, { ...ALONE, LEAN_STATS: "0" }, { ...ALONE, PROFILE_SLICES_LATE: "" }, { ...ALONE, BOARDS_ALONE: "1" }]) {
    const x = await world(SMALL, { vars });
    const keys = await x.run();
    assert.equal(merges(x), true, JSON.stringify(vars));
    assert.ok(keys.includes("ledger-active-ids") && keys.includes("ledger-merged-lb2:"), `the merges' own copies: ${JSON.stringify(vars)}`);
    if (vars === ON || vars.LEAN_ALONE === "0") assert.deepEqual(keys, ALL);
  }
});

test("at production's size: the whole minute job under a 96 MB heap, the same bytes as the two lean steps", { timeout: 900_000 }, async () => {
  const scale = Number(process.env.LEAN_STATS_SCALE ?? 1), dir = fs.mkdtempSync(path.join(os.tmpdir(), "lean-alone-"));
  const helper = new URL("./lean_stats_world.mjs", import.meta.url).pathname;
  const node = (flags, ...args) => spawnSync(process.execPath, ["--expose-gc", "--experimental-strip-types", "--no-warnings", ...flags, helper, ...args], { encoding: "utf8", maxBuffer: 1 << 26 });
  const lines = (r) => r.stdout.split("\n").filter(Boolean).map((l) => JSON.parse(l));
  try {
    const made = node([], "gen", dir, String(scale), "1");
    assert.equal(made.status, 0, made.stderr.slice(-400));
    const info = JSON.parse(made.stdout);
    const run = (o) => {
      const r = node(["--max-old-space-size=96"], "run", dir, JSON.stringify(o));
      assert.equal(r.status, 0, r.stderr.slice(-400));
      return lines(r).at(-1);
    };
    // no small copy stored yet: the job counts it too. Here that loads lib/outcome.ts and its two review files (30 MB parsed and
    // growing), which the real catalogue loads in every isolate and the stand-in one does not: no figure is asked of this run but
    // that it ends under the 96 MB, with the same list.
    const first = run({ vars: ALONE });
    assert.deepEqual(first.keys, WITH_LIVE);
    assert.ok(first.digest[LIVE]);
    // a small copy one minute old (the three runs out of four that do not count it): what is measured below
    const kept = path.join(dir, "kv", encodeURIComponent(LIVE)), at = info.T1 + 600_000;
    fs.writeFileSync(kept, JSON.stringify({ at, value: { at, day: {}, days: {}, people: [], models: [] } }));
    const [list, stats, job] = [{ vars: ON, only: "solved" }, { vars: ON, only: "lean" }, { vars: ALONE }].map(run);
    assert.deepEqual([list.keys, stats.keys], [["made"], ["made"]]);
    assert.deepEqual(job.keys, MADE);
    assert.equal(first.digest[LIST], job.digest[LIST]);
    assert.equal(first.digest[STATS], job.digest[STATS]);
    assert.equal(job.digest[LIST], list.digest[LIST]);
    // (a part's key carries a name of its own making, and the index names the keys: the parts' bytes in their order, the index's length)
    const parts = (d) => Object.keys(d).filter((k) => k.startsWith(`${LIST}:part:`)).sort((a, b) => Number(a.split(".").at(-1)) - Number(b.split(".").at(-1))).map((k) => d[k]);
    assert.ok(parts(job.digest).length > 0);
    assert.deepEqual(parts(job.digest), parts(list.digest));
    assert.equal(job.digest[INDEX].split(":")[0], list.digest[INDEX].split(":")[0]);
    assert.equal(job.digest[STATS], stats.digest[STATS]);
    assert.deepEqual(Object.keys(job.digest).filter((k) => /active-ids|lb2|badge/.test(k)), [], "nothing else of the full merges");
    assert.ok(!job.puts.includes(LIVE), "the small copy is not written again");
    assert.deepEqual(job.logs.map((l) => [l.event, l.outcome, l.entries, l.solved, l.extras]), [["lean_solved", "made", info.entries, info.dbSolved, info.ledgerOnly], ["lean_stats", "made", info.entries, info.dbSolved, info.ledgerOnly]]);
    // what the whole job holds at most, heap and bytes outside it together: the list step's own peak (the list's text twice while the
    // one copy is put together beside the parts), and the statistics after it
    assert.ok(job.peakMB < 85, `peak ${job.peakMB} MB (heap ${job.peakHeapMB}, outside ${job.peakOutsideMB}) at ${job.peakAt}`);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
