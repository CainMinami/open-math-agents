// (LEAN_FEWER) A solved list with fewer rows than the stored one (lib/leansolved.ts fewerAgreed, lib/db.ts leanSolvedCopy).
// One read that lacks rows proves nothing: a page of an answer lost, a database that is behind. Nobody's proof may leave the list
// for that, and an old list is better than a list that lost rows by mistake. So a shorter list is stored only when two attempts,
// minutes apart, each read whole from the database itself, lack EXACTLY the same ids of the stored list, a hundred at most, and the
// database's own statistics, asked at that moment, name none of them any more (ids that the stored statistics did list):
//  - 80 rows really taken back: refused at the first read, stored at the second, with the statistics, and every other row is there;
//  - one read with a page missing: refused, and the next read, whole, makes the list with every row; the same page missing from
//    every answer of the list while the statistics still count its rows: never, however often;
//  - an answer that is a part of an answer (206), or lists that came from stored copies: never, however often;
//  - two reads that lack different rows: refused; the read after, when it agrees with the last one, is let through;
//  - more than the cap: never; a read that lacks the newest proofs (it is behind): never;
//  - ids the statistics never listed, statistics that cannot be read whole: never;
//  - the stored list unread, two reads too close: refused;
//  - stringsIn, which looks for the ids in the statistics a piece at a time, finds them wherever the pieces are cut;
//  - NEVER A ROW THE LEDGER GAVE. The rows that only the ledger gives are in no statistics of the database, so a ledger read short
//    twice in the same way passed every rule above, and real proofs left the list. Each list now keeps a record of what it was made
//    from and of those ids; a shorter list is refused when a shard of the ledger has fewer entries than the record says, when the
//    steps fell by more than the ids lacking, when one of the ids lacking is the ledger's, and when the stored list has no record:
//    a meta gone, a shard out of its meta or halved, an index older by two shards, the steps cut by half, a ledger-only row that
//    its entry no longer gives, rows really taken back while a shard is lost: never, with LEDGER_GUARD or without it;
//  - RUN EVERY MINUTE, as the job is (the other tests jump three minutes, from one turn of the list to the next): between the two
//    attempts the statistics are renewed on their own, without the rows taken back, and the second attempt does not ask again
//    that they list them: 80 rows really taken back leave the list at minute 6; a ledger short for good, never;
//  - without the switch: refused every time, as before, and nothing more is read or written.
// Run: node --experimental-strip-types --no-warnings --test tests/lean-fewer.test.mjs   (Node 22.6+; a few seconds)
import assert from "node:assert/strict";
import test from "node:test";
import { generate, install, installWorld, makeWorld, settle, written } from "./lean_stats_world.mjs";

install();
const { stringsIn } = await import("../lib/leansolved.ts");
const LIST = "json1:ledger-merged-solved:c1", INDEX = `${LIST}:parts`, STATS = "json1:ledger-merged-stats", MARK = "lean-solved:tried", SEEN = "lean-solved:fewer";
const ONLY = "lean-solved:only:", META = "ledger:v1:meta", BMETA = "ledger:v1:bmeta", STEPS = "steps_compact?{}";
const J = (m, k) => JSON.parse(m.get(k).toString("utf8")), P = (m, k, v) => m.set(k, Buffer.from(JSON.stringify(v)));
const ALONE = { LEAN_STATS: "1", LEAN_SOLVED: "1", LIST_PARTS: "1", LEAN_ALONE: "1" }, FEWER = { ...ALONE, LEAN_FEWER: "1" };
const MADE = ["ledger-merged-solved:c1", "ledger-merged-stats"];
/** What a run made, but the small copy of /live (lib/db.ts leanAlone: with every third list, whichever turn that is here). */
const made = (keys) => keys.filter((k) => k !== "live-copy:v1");
const SMALL = await generate(0.02, 1);
const T = SMALL.info.T1 + 660_000, DB = "solved_compact?{}";
let isolates = 0;
/**
 * A world whose database has `extra` more rows that nothing else knows (no entry of the ledger gives them back), at places spread
 * over its list and counted in its statistics, and whose stored list, made by a first run, has them. gone(numbers): the database
 * no longer has these rows, in its list nor in its statistics. page(numbers): only its answer for the list lacks them.
 */
async function world({ vars = FEWER, extra = 150, uncounted = false } = {}) {
  const ctl = { op: () => null, trace: [] };
  const w = makeWorld({ kv: new Map(SMALL.kv), db: new Map(SMALL.db), info: SMALL.info }, { now: T, vars, op: (label, state) => { ctl.trace.push(label); return ctl.op(label, state); } });
  const rows = JSON.parse(w.db.get(DB).toString("utf8")), all = rows.slice();
  for (let i = 0; i < extra; i++) all.splice(100 + 7 * i, 0, [`nobody-${i}`, ...rows[i].slice(1)]);
  const answer = (list) => w.db.set(DB, Buffer.from(JSON.stringify(list)));
  // (uncounted: the statistics never list the extra rows)
  const stats = JSON.parse(w.db.get("stats?{}").toString("utf8")), counted = [...stats.solved, ...all.filter((r) => r[0].startsWith("nobody-") && !uncounted).map((r) => ({ problem_id: r[0], polarity: "proof" }))];
  const count = (out) => w.db.set("stats?{}", Buffer.from(JSON.stringify({ ...stats, solved: counted.filter((c) => !out.has(c.problem_id)) })));
  const names = (numbers) => new Set(numbers.map((i) => `nobody-${i}`));
  answer(all); count(new Set());
  installWorld(w);
  let lib = await import(`../lib/db.ts?f=${++isolates}`);
  const run = async () => { installWorld(w); const r = await lib.renewLedgerMerges(); await settle(); return r; };
  /** Three minutes later (the list's next turn), in a fresh isolate of another data centre. */
  const later = async (minutes = 3) => { w.state.now += minutes * 60_000; w.colo.clear(); lib = await import(`../lib/db.ts?f=${++isolates}`); w.state.puts.length = 0; w.state.logs.length = 0; ctl.trace.length = 0; };
  const x = {
    w, ctl, run, later, all,
    gone: (numbers) => { const out = names(numbers); answer(all.filter((r) => !out.has(r[0]))); count(out); },
    page: (numbers) => { const out = names(numbers); answer(all.filter((r) => !out.has(r[0]))); count(new Set()); },
    whole: () => { answer(all); count(new Set()); },
    said: () => w.state.logs.filter((l) => l.event === "lean_solved").map((l) => [l.outcome, l.why]),
    fewer: () => w.state.logs.filter((l) => l.event === "lean_solved_fewer").map((l) => [l.outcome, l.why, l.ids]),
    /** The ids of the stored list, by its parts in their order, and its date. */
    ids: () => {
      const index = JSON.parse(w.kv.get(INDEX).toString("utf8"));
      return index.value.parts.flatMap((p) => JSON.parse(w.kv.get(`${LIST}:part:${p.k}`).toString("utf8")).value.map((r) => r[0]));
    },
    at: (k = INDEX) => Number(/^\{"at":(\d+)/.exec(w.kv.get(k).subarray(0, 40).toString("latin1"))[1]),
    wrote: () => w.state.puts.filter((k) => written(k) && k !== "json1:desk-solved-floor" && !k.startsWith(ONLY)),
    /** The record kept with the stored list (null: none). */
    record: (at = x.at()) => (w.kv.has(`${ONLY}${at}`) ? J(w.kv, `${ONLY}${at}`) : null),
  };
  assert.ok((await run()).includes("ledger-merged-solved:c1"));
  x.first = x.ids();
  assert.equal(x.first.filter((id) => id.startsWith("nobody-")).length, extra);
  return x;
}
const range = (from, to) => Array.from({ length: to - from }, (_, i) => from + i);
/** The stored list is the first one, untouched. */
const intact = (x) => { assert.deepEqual(x.ids(), x.first); assert.equal(x.at(), T); };

test("80 rows really taken back: refused at the first read, stored at the second with the statistics, every other row still there", async () => {
  const x = await world();
  x.gone(range(0, 80));
  await x.later();
  assert.deepEqual(await x.run(), []);
  assert.deepEqual([x.fewer(), x.said()], [[["refused", "first_read", 80]], [["kept", "fewer_rows"]]]);
  assert.deepEqual(x.wrote(), [MARK, SEEN]);
  assert.deepEqual(x.ctl.trace.filter((l) => l.startsWith("db ")), ["db steps_compact", "db solved_compact", "db stats"], "the second count is asked of the database itself");
  intact(x);
  const seen = JSON.parse(x.w.kv.get(SEEN).toString("utf8"));
  assert.ok(seen.at === x.w.state.now && seen.ids.length === 80 && seen.ids.every((n) => Number.isSafeInteger(n)), "what it lacked, as numbers: no id is kept or logged");
  await x.later();
  assert.deepEqual(made(await x.run()), MADE);
  assert.deepEqual([x.fewer(), x.said()], [[["accepted", "same_twice", 80]], [["made", "ok"]]]);
  const gone = new Set(range(0, 80).map((i) => `nobody-${i}`));
  assert.deepEqual(x.ids(), x.first.filter((id) => !gone.has(id)), "the same list without those 80 rows, in the same order");
  assert.deepEqual([x.at(), x.at(LIST), x.at(STATS)], [x.w.state.now, x.w.state.now, x.w.state.now]);
  assert.equal(x.w.kv.get(SEEN).toString("utf8"), "null", "what let this list through lets no other");
  // and the turn after is an ordinary one
  await x.later();
  assert.deepEqual(made(await x.run()), MADE);
  assert.deepEqual(x.fewer(), []);
});

test("one read with a page missing: refused, and the next read, whole, makes the list with every row; the same page missing every time: never", async () => {
  const x = await world();
  x.page(range(30, 80)); // (50 rows in a row of the answer; the database still has them)
  await x.later();
  assert.deepEqual(await x.run(), []);
  assert.deepEqual([x.fewer(), x.said()], [[["refused", "still_counted", 50]], [["kept", "fewer_rows"]]]);
  assert.equal(x.w.kv.get(SEEN), undefined, "nothing kept of such a read");
  intact(x);
  x.whole();
  await x.later();
  assert.deepEqual(made(await x.run()), MADE);
  assert.deepEqual([x.fewer(), x.ids()], [[], x.first]);
  // the list's answer lacks the same page at every turn, whole in form each time, while the statistics count its rows
  const y = await world();
  y.page(range(30, 80));
  for (let turn = 1; turn <= 4; turn++) {
    await y.later();
    assert.deepEqual(await y.run(), []);
    assert.deepEqual([y.fewer(), y.said()], [[["refused", "still_counted", 50]], [["kept", "fewer_rows"]]], `turn ${turn}`);
    intact(y);
  }
});

test("ids the statistics never listed, or statistics that cannot be read whole: never", async () => {
  // rows really gone, twice the same, but nothing else ever counted them: the second count cannot speak for them
  const x = await world({ uncounted: true });
  x.gone(range(0, 80));
  for (let turn = 1; turn <= 3; turn++) {
    await x.later();
    assert.deepEqual(await x.run(), []);
    assert.deepEqual([x.fewer(), x.said()], [[["refused", "not_in_statistics", 80]], [["kept", "fewer_rows"]]], `turn ${turn}`);
    assert.equal(x.w.kv.get(SEEN), undefined);
    intact(x);
  }
  // the database's statistics cannot be asked (503), answer with a part (206), or stop half-way without an error; the stored ones are gone
  for (const how of [503, 206, "half", "no stored statistics"]) {
    const z = await world();
    z.gone(range(0, 80));
    if (how === "no stored statistics") z.w.kv.delete(STATS);
    else z.ctl.op = (l) => (l === "db stats" ? how : null);
    for (let turn = 1; turn <= 2; turn++) {
      await z.later();
      assert.deepEqual(await z.run(), []);
      assert.deepEqual(z.fewer(), [["refused", "no_second_count", 80]], `${how}, turn ${turn}`);
      assert.equal(z.w.kv.get(SEEN), undefined);
      intact(z);
    }
  }
});

test("stringsIn: the ids a JSON text names, and those of its \"solved\" list, wherever its pieces are cut", async () => {
  const value = { top: [{ problem_id: "in-top", agents: 2 }], solved: [{ problem_id: "a-1", polarity: "proof" }, { problem_id: "é-2", polarity: "proof" }, { problem_id: "q\"x", polarity: "proof" }, { problem_id: "a-10", polarity: "disproof" }], other: "a-3", solvedToday: 4, note: "say \"a-4\"", deep: { solved: "a-5" } };
  const wanted = ["a-1", "é-2", "a-3", "a-4", "a-5", "a-9", "in-top", "q\"x", "a-"];
  const bytes = (v) => Buffer.from(typeof v === "string" ? v : JSON.stringify(v));
  const stream = (b, size) => { let i = 0; return new ReadableStream({ pull(c) { if (i >= b.length) c.close(); else c.enqueue(new Uint8Array(b.subarray(i, (i += size)))); } }); };
  const found = async (b, size) => { const r = await stringsIn(stream(b, size), wanted); return [r.whole, [...r.any].sort(), [...r.solved].sort(), r.listed]; };
  const expected = [true, ["a-1", "a-3", "a-5", "in-top", "é-2"], ["a-1", "é-2"], 16];
  for (const text of [bytes({ at: 5, value }), bytes(value), bytes(JSON.stringify(value, null, 2)), bytes(JSON.stringify(value).replaceAll(":", " : "))]) {
    for (const size of [1, 2, 3, 7, 64, 1 << 20]) assert.deepEqual(await found(text, size), expected, `pieces of ${size}`);
  }
  // not whole: cut anywhere, or followed by something else
  const whole = bytes(value);
  for (const cut of [1, 20, whole.length >> 1, whole.length - 1]) assert.equal((await found(whole.subarray(0, cut), 5))[0], false, `cut at ${cut}`);
  assert.equal((await found(Buffer.concat([whole, bytes("{}")]), 5))[0], false);
  assert.equal((await found(bytes(""), 5))[0], false);
  assert.deepEqual(await found(bytes('{"solved":[]}\n'), 4), [true, [], [], 0]);
});

test("a part of an answer (206), or lists from stored copies: never, however often the same rows are missing", async () => {
  const x = await world();
  x.gone(range(0, 80));
  x.ctl.op = (l) => (l === "db solved_compact" ? 206 : null);
  for (let turn = 1; turn <= 3; turn++) {
    await x.later();
    assert.deepEqual(await x.run(), []);
    assert.deepEqual([x.fewer(), x.said()], [[["refused", "partial_answer", 80]], [["kept", "fewer_rows"]]], `turn ${turn}`);
    assert.equal(x.w.kv.get(SEEN), undefined, "nothing kept of such a read");
    intact(x);
  }
  // from copies of the lists under a minute old (what another reader stored): they are not this attempt's own reads
  const y = await world();
  y.gone(range(0, 80));
  const copy = (fn) => y.w.kv.set(`v1:${fn}?{}`, Buffer.concat([Buffer.from(`{"at":${y.w.state.now - 30_000},"value":`), y.w.db.get(`${fn}?{}`), Buffer.from("}")]));
  for (let turn = 1; turn <= 3; turn++) {
    await y.later();
    copy("steps_compact"); copy("solved_compact");
    assert.deepEqual(await y.run(), []);
    assert.deepEqual([y.fewer(), y.said(), y.ctl.trace.filter((l) => l.startsWith("db "))], [[["refused", "from_a_copy", 80]], [["kept", "fewer_rows"]], []], `turn ${turn}`);
    intact(y);
  }
});

test("two reads that lack different rows: refused; only a read that agrees with the one before it is let through", async () => {
  const x = await world();
  x.gone(range(0, 40));
  await x.later();
  await x.run();
  assert.deepEqual(x.fewer(), [["refused", "first_read", 40]]);
  x.gone(range(20, 60)); // (as many, not the same)
  await x.later();
  assert.deepEqual(await x.run(), []);
  assert.deepEqual(x.fewer(), [["refused", "not_the_same", 40]]);
  intact(x);
  x.gone(range(20, 61)); // (one more)
  await x.later();
  assert.deepEqual(await x.run(), []);
  assert.deepEqual(x.fewer(), [["refused", "not_the_same", 41]]);
  intact(x);
  await x.later();
  assert.deepEqual(made(await x.run()), MADE);
  assert.deepEqual(x.fewer(), [["accepted", "same_twice", 41]]);
  const gone = new Set(range(20, 61).map((i) => `nobody-${i}`));
  assert.deepEqual(x.ids(), x.first.filter((id) => !gone.has(id)));
});

test("more than the cap: never; a read that is behind (it lacks the newest proofs): never", async () => {
  const x = await world();
  x.gone(range(0, 101));
  for (let turn = 1; turn <= 3; turn++) {
    await x.later();
    assert.deepEqual(await x.run(), []);
    assert.deepEqual([x.fewer(), x.said()], [[["refused", "over_the_cap", 101]], [["kept", "fewer_rows"]]], `turn ${turn}`);
    assert.equal(x.w.kv.get(SEEN), undefined);
    intact(x);
  }
  x.gone(range(0, 100)); // (exactly the cap)
  await x.later();
  await x.run();
  await x.later();
  assert.deepEqual(made(await x.run()), MADE);
  assert.deepEqual(x.fewer(), [["accepted", "same_twice", 100]]);
  // a database that is behind: its answer lacks the three newest rows, the same three each time
  const y = await world({ extra: 0 }), rows = JSON.parse(y.w.db.get(DB).toString("utf8"));
  const newest = (i) => [`nobody-new-${i}`, ...rows[0].slice(1, 7), new Date(T - 60_000 + i * 1000).toISOString(), ...rows[0].slice(8)];
  const ahead = [newest(0), newest(1), newest(2), ...rows], stats = JSON.parse(y.w.db.get("stats?{}").toString("utf8"));
  y.w.db.set(DB, Buffer.from(JSON.stringify(ahead)));
  y.w.db.set("stats?{}", Buffer.from(JSON.stringify({ ...stats, solved: [...stats.solved, ...[0, 1, 2].map((i) => ({ problem_id: `nobody-new-${i}`, polarity: "proof" }))] })));
  await y.later();
  assert.deepEqual(made(await y.run()), MADE);
  const before = y.ids(), at = y.at();
  assert.equal(before.filter((id) => id.startsWith("nobody-new-")).length, 3);
  y.w.db.set(DB, Buffer.from(JSON.stringify(rows)));
  y.w.db.set("stats?{}", Buffer.from(JSON.stringify(stats)));
  for (let turn = 1; turn <= 3; turn++) {
    await y.later();
    assert.deepEqual(await y.run(), []);
    assert.deepEqual([y.fewer(), y.said()], [[["refused", "behind", 3]], [["kept", "fewer_rows"]]], `turn ${turn}`);
    assert.equal(y.w.kv.get(SEEN), undefined);
    assert.deepEqual([y.ids(), y.at()], [before, at]);
  }
  // so the newest proofs, really taken back, leave the list only once the database's answer has a newer one: here the second of
  // the three stays (and one of another problem comes), the other two are gone
  const after = [newest(1), [`nobody-newer`, ...newest(3).slice(1)], ...rows];
  y.w.db.set(DB, Buffer.from(JSON.stringify(after)));
  y.w.db.set("stats?{}", Buffer.from(JSON.stringify({ ...stats, solved: [...stats.solved, { problem_id: "nobody-new-1", polarity: "proof" }, { problem_id: "nobody-newer", polarity: "proof" }] })));
  await y.later();
  assert.deepEqual(await y.run(), []);
  assert.deepEqual(y.fewer(), [["refused", "first_read", 2]]);
  await y.later();
  assert.deepEqual(made(await y.run()), MADE);
  assert.deepEqual(y.fewer(), [["accepted", "same_twice", 2]]);
  assert.deepEqual(y.ids().filter((id) => id.startsWith("nobody-")).sort(), ["nobody-new-1", "nobody-newer"]);
});

test("the stored list unread, or two reads too close: refused", async () => {
  const x = await world();
  x.gone(range(0, 80));
  // a part of the stored list cannot be read whole
  x.ctl.op = (l) => (l.startsWith(`kv.get ${LIST}:part:`) ? "half" : null);
  await x.later();
  assert.deepEqual(await x.run(), []);
  assert.deepEqual(x.fewer(), [["refused", "stored_unread", 80]]);
  x.ctl.op = () => null;
  await x.later();
  await x.run();
  assert.deepEqual(x.fewer(), [["refused", "first_read", 80]]);
  // a second attempt one minute later (its mark is gone): it agrees, too soon; what was seen first is kept, and the next turn counts
  const seen = Buffer.from(x.w.kv.get(SEEN));
  x.w.kv.delete(MARK);
  await x.later(1);
  assert.deepEqual(await x.run(), []);
  assert.deepEqual([x.fewer(), Buffer.compare(x.w.kv.get(SEEN), seen)], [[["refused", "too_soon", 80]], 0]);
  intact(x);
  await x.later();
  assert.deepEqual(made(await x.run()), MADE);
  assert.deepEqual(x.fewer(), [["accepted", "same_twice", 80]]);
  // two reads that agree, 18 minutes apart: the first no longer counts
  const y = await world();
  y.gone(range(0, 80));
  await y.later();
  await y.run();
  y.whole();
  for (let turn = 1; turn <= 5; turn++) { await y.later(); await y.run(); assert.deepEqual(y.fewer(), []); }
  y.gone(range(0, 80));
  await y.later();
  const had = y.ids();
  assert.deepEqual(await y.run(), []);
  assert.deepEqual(y.fewer(), [["refused", "first_read", 80]]);
  assert.deepEqual(y.ids(), had);
});

test("without the switch: refused every time, as before, and nothing more is read or written", async () => {
  for (const vars of [ALONE, { ...ALONE, LEAN_FEWER: "0" }]) {
    const x = await world({ vars });
    x.gone(range(0, 80));
    for (let turn = 1; turn <= 3; turn++) {
      await x.later();
      await x.run();
      assert.deepEqual([x.fewer(), x.said()[0]], [[], ["kept", "fewer_rows"]], JSON.stringify(vars));
      assert.equal(x.w.kv.get(SEEN), undefined);
      intact(x);
      assert.deepEqual(x.wrote(), [MARK]);
      assert.ok(!x.ctl.trace.some((l) => l.startsWith(`kv.get ${LIST}:part:`) || l.includes(SEEN)), "the stored list is not read back, nothing is kept");
    }
  }
});

// ---- never a row the ledger gave ----
const GUARDED = { ...FEWER, LEDGER_GUARD: "1" };
const restore = (x, ...keys) => { for (const k of keys) x.w.kv.set(k, SMALL.kv.get(k)); };
/** The ledger, short in the ways it can be read short. */
const SHORT = [
  ["the live ledger's meta gone", (x) => x.w.kv.delete(META)],
  ["the backfill's meta gone", (x) => x.w.kv.delete(BMETA)],
  ["the oldest shard out of its meta and gone", (x) => { const m = J(x.w.kv, BMETA); delete m.shards[0]; P(x.w.kv, BMETA, m); x.w.kv.delete("ledger:v1:b0"); }],
  ["a live shard out of its meta and gone", (x) => { const m = J(x.w.kv, META); delete m.shards[7]; P(x.w.kv, META, m); x.w.kv.delete("ledger:v1:s7"); }],
  ["an index older by two shards", (x) => { const m = J(x.w.kv, META); for (const k of Object.keys(m.shards).slice(-2)) delete m.shards[k]; P(x.w.kv, META, m); }],
  ["a shard with half its entries", (x) => { const s = J(x.w.kv, "ledger:v1:b1"); s.list = s.list.slice(0, s.list.length >> 1); P(x.w.kv, "ledger:v1:b1", s); }],
  ["the steps cut by half", (x) => { const s = J(x.w.db, STEPS); P(x.w.db, STEPS, s.slice(0, s.length >> 1)); }],
];
/** Turns three minutes apart (with the guard's own looks between them): what the shorter-list rule said, and whether a list was stored. */
async function turns(x, n = 6) {
  const said = [], stored = [];
  for (let turn = 1; turn <= n; turn++) {
    await x.later();
    const keys = made(await x.run());
    said.push(...x.fewer().map((f) => `${f[0]}:${f[1]}`));
    if (keys.length) stored.push(turn);
  }
  return { said, stored };
}

test("each list keeps its record, written before it: what it was made from and a number for each id only the ledger gave", async () => {
  const x = await world();
  const record = x.record(), inDatabase = new Set(x.all.map((r) => r[0])), ledgerOnly = x.first.filter((id) => !inDatabase.has(id));
  assert.ok(ledgerOnly.length > 0, "the made-up ledger gives rows the database does not have");
  assert.deepEqual([record.only.length, record.steps, record.entries, record.per.reduce((a, b) => a + b, 0)], [ledgerOnly.length, J(x.w.db, STEPS).length, J(x.w.kv, META).count + J(x.w.kv, BMETA).count, record.entries]);
  assert.ok(record.only.every((n) => Number.isSafeInteger(n)), "numbers, never the ids");
  const puts = x.w.state.puts, at = puts.indexOf(`${ONLY}${x.at()}`);
  assert.ok(at > puts.indexOf(MARK) && at < puts.findIndex((k) => k.startsWith(`${LIST}:part:`)), `the record before the parts: ${puts}`);
  // an ordinary turn: one record more, and none is read (it is read only when a list comes out shorter)
  await x.later();
  assert.deepEqual(made(await x.run()), MADE);
  assert.deepEqual([x.record().only.length, x.ctl.trace.filter((l) => l.includes(ONLY))], [ledgerOnly.length, [`kv.put ${ONLY}${x.at()}`]]);
  // with the guard as well: each its own record
  const g = await world({ vars: GUARDED });
  assert.deepEqual([J(g.w.kv, `lean-solved:made:${g.at()}`).per, g.record().only.length], [record.per, ledgerOnly.length]);
});

test("the ledger read short, the same way at every read: never a shorter list, with the guard or without it", async () => {
  const shorter = [];
  for (const vars of [FEWER, GUARDED]) for (const [name, harm] of SHORT) {
    const x = await world({ vars });
    harm(x);
    const { said, stored } = await turns(x, 7);
    const label = `${name}${vars === GUARDED ? ", with LEDGER_GUARD" : ""}: ${said.join(" ")} / stored at ${stored}`;
    assert.ok(said.every((l) => l === "refused:ledger_fell" || l === "refused:ledger_only"), label);
    if (vars === FEWER) {
      // A list that came out shorter is refused at every turn, for what the record says. (One that came out with as many rows is
      // not this rule's matter: it is stored as it was before, and that is what LEDGER_GUARD is for.)
      if (said.length) { shorter.push(name); assert.deepEqual([said.length, stored], [7, []], label); intact(x); }
      else assert.deepEqual(stored, [1, 2, 3, 4, 5, 6, 7], label);
    } else {
      // with the guard nothing is stored while it refuses (11 minutes), and a shorter list never
      assert.ok(stored.every((turn) => turn >= 5), label);
      if (shorter.includes(name)) { assert.deepEqual(stored, [], label); intact(x); }
    }
  }
  assert.deepEqual(shorter, ["the live ledger's meta gone", "the backfill's meta gone", "a live shard out of its meta and gone", "an index older by two shards"]);
});

test("a row that only the ledger gave and its entry gives no more, every count as before: never (ledger_only)", async () => {
  const x = await world();
  const inDatabase = new Set(x.all.map((r) => r[0])), ledgerOnly = new Set(x.first.filter((id) => !inDatabase.has(id)));
  // (three entries of one shard become statements: as many entries in each shard, three rows fewer)
  let changed = 0;
  for (const key of [...x.w.kv.keys()].filter((k) => /^ledger:v1:[sb]\d+$/.test(k))) {
    const sh = J(x.w.kv, key);
    for (const e of sh.list) if (changed < 3 && ledgerOnly.has(e.id) && e.kind !== "statement") { e.kind = "statement"; changed++; }
    sh.v = `c${changed}`; P(x.w.kv, key, sh);
    const metaKey = key.startsWith("ledger:v1:s") ? META : BMETA, m = J(x.w.kv, metaKey), k = key.replace(/^ledger:v1:[sb]/, "");
    if (m.shards[k]) { m.shards[k].v = sh.v; P(x.w.kv, metaKey, m); }
  }
  assert.equal(changed, 3);
  const { said, stored } = await turns(x, 5);
  assert.deepEqual([stored, [...new Set(said)]], [[], ["refused:ledger_only"]], said.join(" "));
  assert.equal(said.length, 5);
  intact(x);
});

test("rows really taken back while a shard of the ledger is lost: never; once the shard is back, at the second read", async () => {
  for (const vars of [FEWER, GUARDED]) {
    const x = await world({ vars });
    SHORT[2][1](x);
    x.gone(range(0, 60));
    const lost = await turns(x, 7);
    assert.ok(lost.said.length > 0 && lost.said.every((l) => l === "refused:ledger_fell" || l === "refused:ledger_only") && !lost.stored.length, lost.said.join(" "));
    intact(x);
    restore(x, "ledger:v1:b0", BMETA);
    const back = await turns(x, 3);
    assert.deepEqual([back.said.slice(0, 2), back.stored[0]], [["refused:first_read", "accepted:same_twice"], 2], back.said.join(" "));
    const gone = new Set(range(0, 60).map((i) => `nobody-${i}`));
    assert.deepEqual(x.ids(), x.first.filter((id) => !gone.has(id)), "only the 60 rows taken back are gone");
  }
});

test("no record of the stored list: never; the steps taken back with the rows: as before, and more steps than rows: never", async () => {
  // the record gone (or a list stored before the switch was on)
  const x = await world();
  x.w.kv.delete(`${ONLY}${x.at()}`);
  x.gone(range(0, 80));
  const none = await turns(x, 4);
  assert.deepEqual([none.stored, [...new Set(none.said)], none.said.length], [[], ["refused:no_list_record"], 4]);
  intact(x);
  const y = await world({ vars: ALONE });
  assert.equal(y.record(), null);
  y.w.env.LEAN_FEWER = "1";
  y.gone(range(0, 80));
  const before = await turns(y, 3);
  assert.deepEqual([before.stored, [...new Set(before.said)]], [[], ["refused:no_list_record"]]);
  // a record of another shape is no record
  const z = await world();
  P(z.w.kv, `${ONLY}${z.at()}`, { entries: z.record().entries, steps: z.record().steps });
  z.gone(range(0, 80));
  assert.deepEqual([...new Set((await turns(z, 3)).said)], ["refused:no_list_record"]);
  // 80 rows taken back and 80 steps with them: the two reads, as before
  const a = await world();
  a.gone(range(0, 80));
  P(a.w.db, STEPS, J(a.w.db, STEPS).slice(80));
  const both = await turns(a, 2);
  assert.deepEqual([both.said, both.stored], [["refused:first_read", "accepted:same_twice"], [2]]);
  // 80 rows and 81 steps: the steps were read short
  const b = await world();
  b.gone(range(0, 80));
  P(b.w.db, STEPS, J(b.w.db, STEPS).slice(81));
  const more = await turns(b, 4);
  assert.deepEqual([more.stored, [...new Set(more.said)]], [[], ["refused:ledger_fell"]]);
  intact(b);
});

test("with LEDGER_GUARD as well: 80 rows really taken back leave the list at the second read, as without it", async () => {
  const x = await world({ vars: GUARDED });
  x.gone(range(0, 80));
  const { said, stored } = await turns(x, 2);
  assert.deepEqual([said, stored, x.w.state.logs.filter((l) => l.event === "lean_solved_guard" || l.event === "ledger_guard_gave_way")], [["refused:first_read", "accepted:same_twice"], [2], []]);
  const gone = new Set(range(0, 80).map((i) => `nobody-${i}`));
  assert.deepEqual(x.ids(), x.first.filter((id) => !gone.has(id)));
  assert.ok(x.record() && J(x.w.kv, `lean-solved:made:${x.at()}`));
});

test("run every minute: 80 rows really taken back leave the list at the second attempt, minute 6, though the statistics renewed alone between", async () => {
  for (const vars of [FEWER, GUARDED]) for (const n of [80, 10]) {
    const x = await world({ vars }), said = [], alone = [];
    x.gone(range(0, n));
    let stored = 0;
    for (let minute = 1; minute <= 9 && !stored; minute++) {
      await x.later(1);
      const keys = made(await x.run());
      said.push(...x.fewer().map((f) => `${minute} ${f[0]}:${f[1]}:${f[2]}`));
      if (keys.includes("ledger-merged-solved:c1")) stored = minute;
      else if (keys.includes("ledger-merged-stats")) alone.push(minute);
    }
    const label = `${n} rows${vars === GUARDED ? ", with LEDGER_GUARD" : ""}: ${said.join(", ")}; statistics alone at ${alone}`;
    assert.deepEqual(said, [`3 refused:first_read:${n}`, `6 accepted:same_twice:${n}`], label);
    assert.equal(stored, 6, label);
    assert.ok(alone.length > 0 && alone.every((m) => m > 3 && m < 6), `${label} (the case that made the second attempt say not_in_statistics)`);
    const gone = new Set(range(0, n).map((i) => `nobody-${i}`));
    assert.deepEqual(x.ids(), x.first.filter((id) => !gone.has(id)));
  }
});

test("run every minute: a page missing from the list's answer at every read, or the ledger short for good: never", async () => {
  for (const vars of [FEWER, GUARDED]) for (const [name, harm, allowed] of [
    ["a page missing, the statistics still count it", (x) => x.page(range(0, 60)), ["refused:still_counted"]],
    ...SHORT.slice(0, 2).map(([name, harm]) => [name, harm, ["refused:ledger_fell", "refused:ledger_only"]]),
    ["60 rows taken back and the live ledger's meta gone", (x) => { x.gone(range(0, 60)); SHORT[0][1](x); }, ["refused:ledger_fell", "refused:ledger_only"]],
  ]) {
    const x = await world({ vars }), said = [];
    harm(x);
    for (let minute = 1; minute <= 30; minute++) {
      await x.later(1);
      const keys = made(await x.run());
      said.push(...x.fewer().map((f) => `${f[0]}:${f[1]}`));
      assert.ok(!keys.includes("ledger-merged-solved:c1"), `${name}, minute ${minute}`);
    }
    const label = `${name}${vars === GUARDED ? ", with LEDGER_GUARD" : ""}: ${[...new Set(said)]}`;
    assert.ok(said.length >= 5 && said.every((l) => allowed.includes(l)), label);
    intact(x);
  }
});
