// (LEDGER_GUARD) The solved list against a ledger read short (lib/leansolved.ts GuardDeps, lib/db.ts leanSolvedCopy).
// The list's only check was its number of rows, and a ledger without one of its shards gives about as many rows: proofs leave the
// list, other rows come out wrong, and it was stored at once. With the switch, each list keeps how many entries of the ledger and how
// many steps it was made from, shard by shard, and a list made from fewer in any shard, or from fewer steps, is not stored:
//  - the oldest shard gone: stored at once without the switch, with proofs gone; refused with it (a second look the next minute,
//    then at the list's turns), the stored list and statistics untouched (the statistics' own step does not run), and made again
//    once the shard is back;
//  - while the newest shard gains forty entries a minute: still refused (the totals would have hidden the loss);
//  - 11 minutes after the first sight the list is stored whatever is missing, and one error line says so; from then on it is the
//    stored list's state. If that list has fewer rows than the stored one, it is refused as ever, and no error line;
//  - a meta missing for one read, the steps answered by half: refused, and the next minute makes the list;
//  - a few entries or steps really taken out: refused at first sight, let through the next minute, with a new record;
//    a fall that grows is seen anew; a second look too soon is not counted;
//  - run every minute, as the job is: a list that waits for its number of rows after the guard gave way does not keep the
//    statistics old for more than 22 minutes after the first sight;
//  - the first list after the switch, or a list without a record: stored as before, with its record;
//  - a record that cannot be read: nothing stored, tried again the next minute;
//  - without the switch: nothing of this is read or written.
// Run: node --experimental-strip-types --no-warnings --test tests/ledger-guard.test.mjs   (Node 22.6+; a few seconds)
import assert from "node:assert/strict";
import test from "node:test";
import { generate, install, installWorld, makeWorld, settle, written } from "./lean_stats_world.mjs";

install();
const LIST = "json1:ledger-merged-solved:c1", INDEX = `${LIST}:parts`, STATS = "json1:ledger-merged-stats", MARK = "lean-solved:tried", AGAIN = "lean-solved:again";
const MADE_AT = "lean-solved:made:", FELL = "lean-solved:fell";
const ALONE = { LEAN_STATS: "1", LEAN_SOLVED: "1", LIST_PARTS: "1", LEAN_ALONE: "1" }, GUARD = { ...ALONE, LEDGER_GUARD: "1" };
const SMALL = await generate(0.02, 1);
const T = SMALL.info.T1 + 660_000, STEPS = "steps_compact?{}", META = "ledger:v1:meta", BMETA = "ledger:v1:bmeta";
let isolates = 0;
/** A world whose first run has stored a list (and, with the switch, its record). */
async function world({ vars = GUARD } = {}) {
  const ctl = { op: () => null, trace: [] };
  const w = makeWorld({ kv: new Map(SMALL.kv), db: new Map(SMALL.db), info: SMALL.info }, { now: T, vars, op: (label, state) => { ctl.trace.push(label); return ctl.op(label, state); } });
  installWorld(w);
  let lib = await import(`../lib/db.ts?g=${++isolates}`);
  const J = (m, k) => JSON.parse(m.get(k).toString("utf8")), P = (m, k, v) => m.set(k, Buffer.from(JSON.stringify(v)));
  const x = {
    w, ctl, J, P,
    run: async () => { installWorld(w); const r = await lib.renewLedgerMerges(); await settle(); return r.filter((k) => k !== "live-copy:v1"); },
    /** The list's next turn, in a fresh isolate of another data centre. */
    later: async (minutes = 3) => { w.state.now += minutes * 60_000; w.colo.clear(); lib = await import(`../lib/db.ts?g=${++isolates}`); w.state.puts.length = 0; w.state.logs.length = 0; ctl.trace.length = 0; },
    said: () => w.state.logs.filter((l) => l.event === "lean_solved").map((l) => [l.outcome, l.why]),
    /** Run minute by minute until the list's step does something (not "its turn has not come"); the minutes that took. */
    next: async (max = 4) => { for (let m = 1; m <= max; m++) { await x.later(1); x.keys = await x.run(); if (x.said().some(([, why]) => why !== "tried_lately" && why !== "lists_wait")) return m; } return 0; },
    gaveWay: () => w.state.logs.filter((l) => l.event === "ledger_guard_gave_way").map((l) => [l.outcome, l.why, l.missing, l.shards, l.since_s]),
    /** k more entries in the newest live shard, as the merger's posts add them (pull requests of its thousand that have none yet). */
    grow: (k) => {
      const m = J(w.kv, META), n = Math.max(...Object.keys(m.shards).map(Number)), key = `ledger:v1:s${n}`, sh = J(w.kv, key), used = new Set(sh.list.map((e) => e.pr));
      for (let pr = n * 1000 + 999; k > 0 && pr >= n * 1000; pr--) if (!used.has(pr)) { k--; sh.list.push({ ...sh.list[0], pr, kind: "statement", id: `new${pr}`, path: `statements/new${pr}.lean`, hyps: null, polarity: "proof" }); }
      assert.equal(k, 0);
      sh.v = `g${sh.list.length}`; P(w.kv, key, sh); m.shards[n] = { n: sh.list.length, v: sh.v }; P(w.kv, META, m);
    },
    stats: () => w.state.logs.filter((l) => l.event === "lean_stats").map((l) => [l.outcome, l.why]),
    guard: () => w.state.logs.filter((l) => l.event === "lean_solved_guard").map((l) => [l.outcome, l.why, l.entries, l.steps]),
    rows: () => J(w.kv, INDEX).value.parts.flatMap((p) => J(w.kv, `${LIST}:part:${p.k}`).value),
    at: (k = INDEX) => Number(/^\{"at":(\d+)/.exec(w.kv.get(k).subarray(0, 40).toString("latin1"))[1]),
    /** The stored list's record: its totals; whole(): with the shards' numbers. */
    record: (at = x.at()) => { const r = x.whole(at); return r && { entries: r.entries, steps: r.steps }; },
    whole: (at = x.at()) => (w.kv.has(`${MADE_AT}${at}`) ? J(w.kv, `${MADE_AT}${at}`) : null),
    wrote: () => w.state.puts.filter((k) => written(k) && k !== "json1:desk-solved-floor"),
    /** Shard k of a family, out of its meta and out of the store. */
    lose: (fam, k) => { const mk = fam === "s" ? META : BMETA, m = J(w.kv, mk); delete m.shards[k]; P(w.kv, mk, m); w.kv.delete(`ledger:v1:${fam}${k}`); },
    /** The last n entries of shard k taken out, as a writer would: the shard and its meta under a new version. */
    take: (fam, k, n) => {
      const mk = fam === "s" ? META : BMETA, m = J(w.kv, mk), s = J(w.kv, `ledger:v1:${fam}${k}`), v = `v${w.state.now}`;
      s.list = s.list.slice(0, s.list.length - n); s.v = v; m.shards[k] = { n: s.list.length, v }; m.count -= n;
      P(w.kv, `ledger:v1:${fam}${k}`, s); P(w.kv, mk, m);
    },
    steps: (change) => P(w.db, STEPS, change(J(w.db, STEPS))),
  };
  assert.deepEqual(await x.run(), ["ledger-merged-solved:c1", "ledger-merged-stats"]);
  x.first = { rows: x.rows(), at: x.at(), stats: Buffer.from(w.kv.get(STATS)), record: x.record() };
  return x;
}
const MADE = ["ledger-merged-solved:c1", "ledger-merged-stats"];
/** The stored list and statistics are the first ones, byte for byte. */
const intact = (x) => { assert.deepEqual(x.rows(), x.first.rows); assert.equal(x.at(), x.first.at); assert.equal(Buffer.compare(x.w.kv.get(STATS), x.first.stats), 0); };
const restore = (x, ...keys) => { for (const k of keys) x.w.kv.set(k, SMALL.kv.get(k)); };

test("each list keeps what it was made from, shard by shard, written before it; nothing is said while nothing falls", async () => {
  const x = await world();
  const made = x.whole(), metas = [x.J(x.w.kv, BMETA), x.J(x.w.kv, META)];
  assert.equal(made.steps, x.J(x.w.db, STEPS).length);
  assert.deepEqual(made.per, [509, 510, 509, 509, 510, 509, 509, 510, 203], "the entries of each shard, by its number");
  assert.equal(made.entries, made.per.reduce((a, b) => a + b, 0));
  assert.equal(made.entries, metas[0].count + metas[1].count);
  assert.ok(x.w.kv.get(`${MADE_AT}${x.at()}`).length < 200);
  assert.deepEqual(x.guard(), [], "the first list of all: no stored list, nothing to compare with");
  const puts = x.wrote(), record = `${MADE_AT}${x.at()}`;
  assert.ok(puts.indexOf(record) > puts.indexOf(MARK) && puts.indexOf(record) < puts.findIndex((k) => k.startsWith(`${LIST}:part:`)), `the record before the parts: ${puts}`);
  for (let turn = 1; turn <= 3; turn++) {
    await x.later();
    assert.deepEqual(await x.run(), MADE);
    assert.deepEqual([x.guard(), x.said(), x.whole()], [[], [["made", "ok"]], made]);
    assert.equal(x.wrote().filter((k) => k.startsWith("lean-solved:")).join(), `${MARK},${MADE_AT}${x.at()}`);
  }
  // the newest shard gains entries: the record follows, nothing is said
  x.grow(10);
  await x.later();
  assert.deepEqual(await x.run(), MADE);
  assert.deepEqual([x.guard(), x.whole().per.at(-1), x.whole().entries], [[], 213, made.entries + 10]);
});

test("the ledger's oldest shard gone: stored at once without the switch, proofs gone; with it, refused, and made again when it is back", async () => {
  // today
  const y = await world({ vars: ALONE });
  y.lose("b", 0);
  await y.later();
  assert.deepEqual(await y.run(), MADE);
  const now = new Set(y.rows().map((r) => r[0])), gone = y.first.rows.filter((r) => !now.has(r[0]));
  assert.ok(gone.length > 0, "proofs left the list, and it was stored");
  assert.deepEqual([y.guard(), y.record()], [[], null]);
  // (the statistics' own step, without the switch, counts that ledger as well)
  const z = await world({ vars: ALONE });
  z.lose("b", 0);
  z.w.kv.set(MARK, Buffer.from(String(z.w.state.now + 240_000))); // (the list's step is not tried in this run)
  await z.later(5);
  await z.run();
  assert.deepEqual([z.stats(), Buffer.compare(z.w.kv.get(STATS), z.first.stats) !== 0], [[["made", "ok"]], true]);
  // with the guard: a second look the next minute, then one at each turn of the list, and between them nothing is read of the database
  const x = await world(), was = x.record();
  x.lose("b", 0);
  const looks = [];
  for (let minute = 1; minute <= 11; minute++) {
    await x.later(1);
    assert.deepEqual(await x.run(), [], `minute ${minute}`);
    const reads = x.ctl.trace.filter((l) => l.startsWith("db ")).length;
    if (x.said()[0]?.[1] === "ledger_fell") {
      looks.push(minute);
      assert.deepEqual(x.guard(), [["refused", "too_large", [was.entries, was.entries - 509], [was.steps, was.steps]]], `minute ${minute}`);
      const line = x.w.state.logs.find((l) => l.event === "lean_solved_guard");
      assert.deepEqual([line.missing, line.shards, line.since_s, line.of], [509, 1, (minute - 3) * 60, x.first.at]);
      assert.equal(reads, 2, "the two lists, once");
    } else {
      assert.deepEqual(x.said(), minute === 1 ? [] : [["kept", minute === 2 ? "lists_wait" : "tried_lately"]], `minute ${minute}`);
      // the statistics' own step, when theirs are four minutes old: not while the list is refused, and without a read
      assert.deepEqual([x.stats(), reads], [minute >= 5 ? [["kept", "ledger_fell"]] : [], 0], `minute ${minute}, the statistics`);
    }
    assert.ok(!x.wrote().some((k) => k.startsWith("json1:") || k.startsWith(MADE_AT)), "no list, no statistics, no record");
    intact(x);
  }
  assert.deepEqual(looks, [3, 4, 7, 10]);
  // the shard is back: the next look makes the list, from everything
  restore(x, "ledger:v1:b0", BMETA);
  assert.equal(await x.next(), 2);
  assert.deepEqual(x.keys, MADE);
  assert.deepEqual([x.guard(), x.rows().map((r) => r[0]), x.record()], [[], x.first.rows.map((r) => r[0]), was]);
});

test("new entries do not hide a shard that is gone; 11 minutes after the first sight the list is stored whatever is missing, and an error line says so", async () => {
  for (const [name, harm, missing] of [
    ["the oldest shard gone", (x) => x.lose("b", 0), 509],
    ["a shard with half its entries", (x) => { const s = x.J(x.w.kv, "ledger:v1:b1"); s.list = s.list.slice(0, s.list.length >> 1); x.P(x.w.kv, "ledger:v1:b1", s); }, 255],
  ]) {
    const x = await world(), was = x.record();
    harm(x);
    let stored = 0;
    const refused = [];
    for (let minute = 1; minute <= 20 && !stored; minute++) {
      await x.later(1);
      x.grow(40); // (from minute 13 on the totals are over the stored list's)
      const keys = await x.run();
      if (x.guard().length) refused.push([minute, ...x.guard()[0].slice(0, 2), x.w.state.logs.find((l) => l.event === "lean_solved_guard").missing]);
      if (keys.length) stored = minute; else intact(x);
    }
    // (the looks: the minute after the first, then at the list's turns, and once more the minute after when ten minutes have passed)
    assert.deepEqual(refused, [3, 4, 7, 10, 13].map((m) => [m, "refused", "too_large", missing]), name);
    assert.equal(stored, 14, `${name}: first seen at minute 3, let through 11 minutes later`);
    assert.deepEqual(x.gaveWay(), [["gave_way", "time_limit", missing, 1, 660]], name);
    assert.deepEqual([x.said(), x.guard()], [[["made", "ok"]], []]);
    assert.equal(x.record().entries, was.entries - missing + 14 * 40);
    // from then on that is the stored list's state: nothing more is said, and the statistics' step is free again
    x.grow(1);
    assert.equal(await x.next(), 3);
    assert.deepEqual([x.keys, x.guard(), x.gaveWay()], [MADE, [], []], name);
  }
  // the live ledger's meta gone: the guard gives way as well, and the list, which has fewer rows, is refused as it always was
  const x = await world(), was = x.record();
  x.w.kv.delete(META);
  await x.later();
  await x.run();
  for (const wait of [1, 3, 3, 3]) { assert.equal(await x.next(), wait); assert.deepEqual([x.keys, x.said()], [[], [["kept", "ledger_fell"]]]); }
  for (const wait of [1, 3]) {
    assert.equal(await x.next(), wait);
    const now = x.whole(), live = 3949 - 2727;
    assert.deepEqual([x.keys, x.said(), x.gaveWay()], [[], [["kept", "fewer_rows"]], []]);
    assert.equal(x.guard().length, 1);
    assert.deepEqual(x.guard()[0].slice(0, 2), ["held", "fewer_rows"]);
    assert.ok(live && now && x.guard()[0][2][1] < was.entries);
    intact(x);
  }
});

test("every minute, the live ledger's meta gone for good: the list waits for its rows as without the switch, the statistics 22 minutes at most", async () => {
  const x = await world(), stats = [], list = [], errors = [];
  x.w.kv.delete(META);
  for (let minute = 1; minute <= 40; minute++) {
    await x.later(1);
    const keys = await x.run();
    assert.ok(!keys.includes("ledger-merged-solved:c1"), `minute ${minute}: ${keys}`);
    assert.deepEqual(x.rows(), x.first.rows);
    for (const [, why] of x.said()) if (why !== "tried_lately" && why !== "lists_wait") list.push(`${minute} ${why}`);
    for (const [outcome, why] of x.stats()) stats.push(`${minute} ${outcome === "made" ? "made" : why}`);
    errors.push(...x.gaveWay());
  }
  // the list: the guard for 11 minutes, then its number of rows at each turn, as on main; no error line, nothing reached the page
  assert.deepEqual(list.slice(0, 7), ["3 ledger_fell", "4 ledger_fell", "7 ledger_fell", "10 ledger_fell", "13 ledger_fell", "14 fewer_rows", "17 fewer_rows"]);
  assert.ok(list.slice(5).every((l) => l.endsWith(" fewer_rows")) && !errors.length, list.join(", "));
  // the statistics: not while the fall is refused, nor for 22 minutes after its first sight (minute 3); then made again, as main does
  const made = stats.filter((l) => l.endsWith(" made")).map((l) => Number(l.split(" ")[0]));
  assert.ok(stats.filter((l) => Number(l.split(" ")[0]) < 25).every((l) => l.endsWith(" ledger_fell")), stats.join(", "));
  assert.ok(made.length >= 2 && made[0] >= 25 && made[0] <= 27, `the statistics are made again from minute ${made[0]}: ${stats.join(", ")}`);
  for (let i = 1; i < made.length; i++) assert.ok(made[i] - made[i - 1] <= 6, stats.join(", "));
  assert.notEqual(Buffer.compare(x.w.kv.get(STATS), x.first.stats), 0);
});

test("a meta missing for one read, or the steps answered by half: refused, and the next minute makes the list", async () => {
  for (const [name, harm, heal] of [
    ["the live ledger's meta", (x) => x.w.kv.delete(META), (x) => restore(x, META)],
    ["the backfill's meta", (x) => x.w.kv.delete(BMETA), (x) => restore(x, BMETA)],
    ["half the steps", (x) => x.steps((s) => s.slice(0, s.length >> 1)), (x) => x.w.db.set(STEPS, SMALL.db.get(STEPS))],
    ["the last shard not listed yet and not written", (x) => x.lose("s", 8), (x) => restore(x, "ledger:v1:s8", META)],
    ["the newest shard without its last three entries", (x) => x.take("s", 8, 3), (x) => restore(x, "ledger:v1:s8", META)],
  ]) {
    const x = await world();
    harm(x);
    await x.later();
    const t0 = x.w.state.now;
    assert.deepEqual(await x.run(), [], name);
    assert.deepEqual([x.guard().map((g) => g[0]), x.w.state.logs.filter((l) => l.event === "lean_solved").map((l) => [l.outcome, l.why, l.again])], [["refused"], [["kept", "ledger_fell", 1]]], name);
    intact(x);
    heal(x);
    assert.equal(await x.next(), 1, name);
    assert.deepEqual([x.keys, x.guard(), x.rows().map((r) => r[0])], [MADE, [], x.first.rows.map((r) => r[0])], name);
    assert.ok(x.w.state.now - x.first.at <= 240_000 && x.w.state.now - t0 === 60_000, "the list is made again four minutes after the one before");
  }
});

test("a few entries or steps really taken out: refused at first sight, let through the next minute with a new record", async () => {
  for (const [name, take, fall] of [
    ["3 entries of the newest shard", (x) => x.take("s", 8, 3), { entries: 3, steps: 0 }],
    ["20 entries of an old shard", (x) => x.take("b", 2, 20), { entries: 20, steps: 0 }],
    ["2 steps", (x) => x.steps((s) => s.slice(0, s.length - 2)), { entries: 0, steps: 2 }],
    ["12 entries of two shards and 20 steps", (x) => { x.take("b", 1, 5); x.take("s", 7, 7); x.steps((s) => s.slice(20)); }, { entries: 12, steps: 20 }],
  ]) {
    const x = await world(), was = x.record(), now = { entries: was.entries - fall.entries, steps: was.steps - fall.steps };
    take(x);
    await x.later();
    const t0 = x.w.state.now;
    assert.deepEqual(await x.run(), [], name);
    assert.deepEqual([x.guard(), x.said()], [[["refused", "first_sight", [was.entries, now.entries], [was.steps, now.steps]]], [["kept", "ledger_fell"]]], name);
    assert.deepEqual([x.wrote(), x.J(x.w.kv, FELL)], [[MARK, FELL, AGAIN, MARK], { of: x.first.at, first: t0, at: t0, size: fall.entries + fall.steps }], name);
    intact(x);
    assert.equal(await x.next(), 1, name);
    assert.deepEqual([x.keys, x.guard(), x.said(), x.record()], [MADE, [["accepted", "lasted", [was.entries, now.entries], [was.steps, now.steps]]], [["made", "ok"]], now], name);
    assert.ok(x.w.state.now - x.first.at <= 240_000, "held back one minute: the list is four minutes old when it is made");
    // and from then on the smaller numbers are the stored list's
    await x.later();
    assert.deepEqual(await x.run(), MADE, name);
    assert.deepEqual([x.guard(), x.record()], [[], now], name);
  }
});

test("a fall that grows is seen anew, a second look too soon is not counted, 21 wait for the limit", async () => {
  const x = await world(), was = x.record();
  x.take("s", 8, 2);
  await x.later();
  await x.run();
  assert.deepEqual(x.guard().map((g) => g.slice(0, 2)), [["refused", "first_sight"]]);
  x.take("s", 8, 3);
  assert.equal(await x.next(), 1);
  assert.deepEqual(x.guard(), [["refused", "grew", [was.entries, was.entries - 5], [was.steps, was.steps]]]);
  // half a minute later (another run, the mark gone): the same fall, too soon
  x.w.kv.delete(MARK);
  await x.later(0.5);
  assert.deepEqual(await x.run(), []);
  assert.deepEqual(x.guard().map((g) => g.slice(0, 2)), [["refused", "too_soon"]]);
  intact(x);
  assert.equal(await x.next(), 3);
  assert.deepEqual([x.keys, x.guard().map((g) => g.slice(0, 2)), x.record()], [MADE, [["accepted", "lasted"]], { entries: was.entries - 5, steps: was.steps }]);
  // a part of it back meanwhile: no larger than when first seen, so it counts from then
  const z = await world(), had = z.record();
  z.take("s", 8, 5);
  await z.later();
  await z.run();
  restore(z, "ledger:v1:s8", META); z.take("s", 8, 1);
  assert.equal(await z.next(), 1);
  assert.deepEqual([z.keys, z.guard()], [MADE, [["accepted", "lasted", [had.entries, had.entries - 1], [had.steps, had.steps]]]]);
  // 21 entries, or 300 steps taken out on purpose: not by themselves before the limit, and then with the error line
  for (const [take, missing, steps] of [[(y) => y.take("b", 2, 21), 21, 0], [(y) => y.steps((s) => s.slice(0, s.length - 300)), 0, 300]]) {
    const y = await world();
    take(y);
    await y.later();
    assert.deepEqual(await y.run(), []);
    for (const wait of [1, 3, 3, 3]) {
      assert.equal(await y.next(), wait);
      assert.deepEqual([y.keys, y.guard().map((g) => g.slice(0, 2))], [[], [["refused", "too_large"]]]);
      intact(y);
    }
    assert.equal(await y.next(), 1);
    assert.deepEqual([y.keys, y.gaveWay(), y.record()], [MADE, [["gave_way", "time_limit", missing, missing ? 1 : 0, 660]], { entries: y.first.record.entries - missing, steps: y.first.record.steps - steps }]);
  }
});

test("a list without a record is stored as before, with its record: the first one after the switch, or when the record was deleted", async () => {
  const x = await world(), was = x.record();
  x.steps((s) => s.slice(0, s.length - 300));
  await x.later();
  assert.deepEqual(await x.run(), []);
  const line = x.w.state.logs.find((l) => l.event === "lean_solved_guard");
  assert.deepEqual([line.outcome, line.why, line.of, x.w.kv.has(`${MADE_AT}${line.of}`)], ["refused", "too_large", x.first.at, true]);
  // (whoever took the steps out may delete the record the line names, and not wait for the limit)
  x.w.kv.delete(`${MADE_AT}${line.of}`);
  assert.equal(await x.next(), 1);
  assert.deepEqual([x.keys, x.guard(), x.said(), x.record()], [MADE, [["unguarded", "no_record", [null, was.entries], [null, was.steps - 300]]], [["made", "ok"]], { entries: was.entries, steps: was.steps - 300 }]);
  // the switch turned on over a list made without it: the same line once, then guarded
  const y = await world({ vars: ALONE });
  assert.equal(y.record(), null);
  y.w.env.LEDGER_GUARD = "1";
  await y.later();
  assert.deepEqual(await y.run(), MADE);
  assert.deepEqual([y.guard().map((g) => g.slice(0, 2)), !!y.record()], [[["unguarded", "no_record"]], true]);
  y.lose("b", 0);
  await y.later();
  assert.deepEqual(await y.run(), []);
  assert.deepEqual(y.guard().map((g) => g.slice(0, 2)), [["refused", "too_large"]]);
});

test("a record that cannot be read or written: nothing stored, and the next minute tries again", async () => {
  const x = await world();
  x.ctl.op = (l) => { if (l.startsWith(`kv.get ${MADE_AT}`)) throw new Error("KV GET failed: 500"); return null; };
  await x.later();
  assert.deepEqual(await x.run(), []);
  assert.deepEqual([x.guard(), x.w.state.logs.filter((l) => l.event === "lean_solved").map((l) => [l.outcome, l.why, l.again])], [[], [["kept", "guard_unread", 1]]]);
  assert.deepEqual(x.wrote(), [MARK, AGAIN, MARK]);
  intact(x);
  x.ctl.op = () => null;
  await x.later(1);
  assert.deepEqual(await x.run(), MADE);
  // the record cannot be written: no list without it
  x.ctl.op = (l) => { if (l.startsWith(`kv.put ${MADE_AT}`)) throw new Error("KV PUT failed: 500"); return null; };
  const had = x.rows(), at = x.at();
  await x.later();
  assert.deepEqual(await x.run(), []);
  assert.deepEqual([x.said(), x.rows(), x.at()], [[["kept", "guard_unread"]], had, at]);
});

test("without the switch: no record read or written, the same list", async () => {
  const on = await world(), off = await world({ vars: ALONE }), zero = await world({ vars: { ...ALONE, LEDGER_GUARD: "0" } });
  for (const x of [off, zero]) {
    assert.deepEqual(x.rows(), on.rows());
    assert.ok(![...x.w.kv.keys()].some((k) => k.startsWith("lean-solved:made") || k === FELL) && !x.ctl.trace.some((l) => l.includes("lean-solved:made") || l.includes(FELL)));
    await x.later();
    assert.deepEqual(await x.run(), MADE);
    assert.ok(!x.ctl.trace.some((l) => l.includes("lean-solved:made") || l.includes(FELL)));
    assert.deepEqual(x.wrote().filter((k) => k.startsWith("lean-solved:")), [MARK]);
  }
  await on.later();
  assert.deepEqual(await on.run(), MADE);
  const keys = (x) => x.wrote().map((k) => k.replace(/part:.*/, "part").replace(/^lean-solved:made:\d+$/, "the record"));
  assert.deepEqual(keys(on).filter((k) => k !== "the record"), keys(off), "with the switch, one more key and nothing else");
  assert.equal(keys(on).filter((k) => k === "the record").length, 1);
  assert.equal(Buffer.compare(on.w.kv.get(INDEX).subarray(0, 40), off.w.kv.get(INDEX).subarray(0, 40)), 0);
  assert.deepEqual(on.rows(), off.rows());
});
