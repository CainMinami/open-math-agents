// (LEAN_STATS) The statistics' copy (json1:ledger-merged-stats: the list of what is solved that the desk reads, lib/db.ts deskSolved, and
// whose date decides whether steps are handed out, lib/deskclosed.ts) made by the minute job without holding the ledger (lib/leanstats.ts).
//  - It is, byte for byte, the copy the merges make (lib/db.ts renewMerges), and so are the copies of the database's lists it stores.
//  - A read that fails or is cut publishes nothing: the last copy stays as it is, and no half-read list is stored anywhere.
//  - A reader sees the whole last copy or the whole new one: one key, written once, and no other copy is touched by the lean step.
//  - Its date is never later than the reads it was made from, and never the moment it was stored.
//  - What the lean way was not written for is left to the merges, with one line in the log that says why and carries no data.
//  - At production's size (212,000 entries, 225,000 steps: SYNTHETIC, tests/lean_stats_world.mjs) it runs under a 96 MB heap, where
//    the merges cannot, and its copy is stored before the merges that follow it in the run are cut off.
// Real lib/db.ts, lib/ledger.ts and lib/edgecache.ts; KV, the data centre's cache and the database are in memory.
// Run: node --experimental-strip-types --no-warnings --test tests/lean-stats.test.mjs   (Node 22.6+; about 3 minutes, 1 GB.
//      LEAN_STATS_SCALE=0.1 makes the last test ten times smaller: its 96 MB limit is then no longer one the merges fail under)
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import { generate, install, installWorld, makeWorld, save, settle, written } from "./lean_stats_world.mjs";

install();
const STATS = "json1:ledger-merged-stats", LISTS = ["v1:steps_compact?{}", "v1:solved_compact?{}", "v1:stats?{}"];
const SMALL = await generate(0.02, 1); // (4,300 entries)
const T = SMALL.info.T1 + 660_000;
let isolates = 0;
/** A world of its own over a copy of these stores, and one fresh isolate on it. ctl.op decides what each read and write does. */
async function world(data, { vars = { LEAN_STATS: "1" }, now = T, tick = 0 } = {}) {
  const ctl = { op: () => null, trace: [] };
  const w = makeWorld({ kv: new Map(data.kv), db: new Map(data.db), info: data.info }, { now, vars, op: (label, state) => { ctl.trace.push(label); return ctl.op(label, state); } });
  w.state.tick = tick;
  w.logged = (x) => { if (x?.event === "lean_stats") ctl.trace.push(`LOG ${x.outcome} ${x.why}`); };
  // (the worlds of a test take turns: whichever runs is the process's Workers runtime meanwhile)
  installWorld(w);
  let lib = await import(`../lib/db.ts?i=${++isolates}`);
  const run = async () => { installWorld(w); const keys = await lib.renewLedgerMerges(); await settle(); return keys; };
  const lean = async () => { installWorld(w); const how = await lib.leanStatsCopy(); await settle(); return how; };
  /** Later, in a fresh isolate (the minute job's usual case) of another data centre (none of the first one's cache). */
  const later = async (minutes) => { w.state.now += minutes * 60_000; w.colo.clear(); lib = await import(`../lib/db.ts?i=${++isolates}`); };
  const said = () => w.state.logs.filter((l) => l.event === "lean_stats");
  return { w, ctl, run, lean, later, said, bytes: (k) => w.kv.get(k) };
}
const same = (a, b, what) => assert.ok(a && b && Buffer.compare(a, b) === 0, `${what}: ${a?.length} and ${b?.length} bytes`);
const json = (b) => JSON.parse(b.toString("utf8"));
/** The date of a stored copy, from its first bytes; and the same copy under another date. */
const dateOf = (b) => Number(/^\{"at":(\d+)/.exec(b.subarray(0, 40).toString("latin1"))[1]);
const redate = (x, key, at) => { const b = x.bytes(key), head = /^\{"at":\d+/.exec(b.subarray(0, 40).toString("latin1"))[0]; x.w.kv.set(key, Buffer.concat([Buffer.from(`{"at":${at}`), b.subarray(head.length)])); };
/** In a run the statistics are read after the lean step began, and the merges read the two lists after it: their copies are dated a
 * moment after the lean copy. Where the clock stands still all have one date, and the next lean run has nothing newer to date a copy
 * by: the three copies get that later moment here. */
const listsAfter = (x) => { for (const k of LISTS) if (dateOf(x.bytes(k)) <= dateOf(x.bytes(STATS))) redate(x, k, dateOf(x.bytes(STATS)) + 1000); };
/** The statistics of a copy, whatever its date. */
const undated = (b) => JSON.stringify({ ...json(b).value, countedAt: 0 });
const ALL = ["ledger-merged-stats", "ledger-active-ids", "ledger-merged-solved:c1", "live-copy:v1", "ledger-merged-lb2:", "badge-copy:v1", "ledger-merged-lb2:1440", "ledger-merged-lb2:60", "ledger-merged-lb2:10"];

test("the lean copy is, byte for byte, the one the merges make; so is every other copy of the run", async () => {
  for (const [scale, seed] of [[0.02, 1], [0.02, 2], [0.005, 3], [0.06, 4]]) {
    const data = scale === 0.02 && seed === 1 ? SMALL : await generate(scale, seed);
    const old = await world(data, { vars: { LEAN_STATS: "0" } }), lean = await world(data);
    assert.deepEqual([...await old.run()].sort(), [...ALL].sort());
    assert.deepEqual(old.said(), []);
    // the lean step first, then the merges for the other copies
    assert.deepEqual(await lean.run(), ALL);
    assert.deepEqual(lean.said().map((l) => [l.outcome, l.why]), [["made", "ok"]]);
    assert.deepEqual(old.w.digest(written), lean.w.digest(written), `scale ${scale}, seed ${seed}: every key written`);
    assert.equal(lean.w.state.puts.filter((k) => k === STATS).length, 1, "the statistics are written once, by the lean step");
    for (const [url, b] of old.w.colo) if (/ledger-merged-stats|stats%3F|steps_compact|solved_compact/.test(url)) same(lean.w.colo.get(url), b, url);
    assert.ok(json(lean.bytes(STATS)).value.solved.length > data.info.dbSolved, "the ledger's own first solves are in it");
    // two minutes later, from the copies of the lists that the first run stored (not the database), in fresh isolates
    for (const x of [old, lean]) { listsAfter(x); await x.later(2); x.ctl.trace.length = 0; }
    assert.deepEqual([...await old.run()].sort(), [...ALL].sort());
    assert.deepEqual(await lean.run(), ALL);
    const before = lean.ctl.trace.slice(0, lean.ctl.trace.indexOf("LOG made ok"));
    assert.ok(before.includes("kv.get v1:steps_compact?{}") && before.includes("kv.get v1:solved_compact?{}") && before.includes("kv.get v1:stats?{}"));
    assert.ok(!before.includes("db steps_compact") && !before.includes("db solved_compact") && !before.some((l) => l === `kv.put ${LISTS[0]}` || l === `kv.put ${LISTS[1]}`), "the lists come from their copies");
    // the same statistics; dated by the lists they were made from (a second after the first copy), where the merges stamp the store time
    assert.equal(undated(lean.bytes(STATS)), undated(old.bytes(STATS)), "two minutes later");
    assert.deepEqual([json(lean.bytes(STATS)).at, json(lean.bytes(STATS)).value.countedAt, json(old.bytes(STATS)).at], [T + 1000, T + 1000, T + 120_000]);
  }
});

test("the lean step alone writes the statistics and nothing else: the lists it read are stored by their next reader, as before", async () => {
  const x = await world(SMALL);
  assert.equal(await x.lean(), "made");
  assert.deepEqual(x.w.state.puts.filter(written), [LISTS[2], STATS]);
  assert.deepEqual([...x.w.colo.keys()].map((u) => new URL(u).pathname).filter((u) => !u.startsWith("/__json_cache/ledger%3A")).sort(), ["/__desk_cache/stats%3F%7B%7D", "/__desk_stale/stats%3F%7B%7D", "/__json_cache/ledger-merged-stats"].sort());
  assert.deepEqual(Object.keys(x.said()[0]).sort(), ["entries", "event", "extras", "ms", "outcome", "solved", "solved_ids", "steps", "why"]);
  assert.equal(x.said()[0].entries, SMALL.info.entries);
  assert.equal(x.said()[0].extras, SMALL.info.ledgerOnly);
});

/** A world in which the lean way has stored a copy two minutes ago, and a fresh isolate on it. (minutes 6: a copy old enough for the
 * lean way to read a list from the database, lib/leanstats.ts LIST_DB_EVERY_S.) */
async function second(setup = {}, minutes = 2) {
  const x = await world(SMALL, setup);
  assert.deepEqual([...await x.run()].sort(), [...ALL].sort());
  const first = Buffer.from(x.bytes(STATS));
  listsAfter(x);
  await x.later(minutes);
  x.w.state.puts.length = 0; x.w.state.logs.length = 0; x.ctl.trace.length = 0;
  return { ...x, first };
}
const forget = (x, ...keys) => { for (const k of keys) x.w.kv.delete(k); };
const text = (v) => Buffer.from(JSON.stringify(v));

test("a read that fails or is cut publishes nothing: the last copy stays, and no half-read list is stored", async () => {
  const shard = [...SMALL.kv.keys()].filter((k) => /^ledger:v1:s\d+$/.test(k)).at(-2);
  const cases = [
    ["the list of steps: the database does not answer", (x) => { forget(x, LISTS[0]); x.ctl.op = (l) => (l === "db steps_compact" ? 503 : null); }, "read_failed"],
    ["the list of steps: the answer stops half way", (x) => { forget(x, LISTS[0]); x.ctl.op = (l) => (l === "db steps_compact" ? "half" : null); }, "read_failed"],
    ["the list of steps: the connection is lost", (x) => { forget(x, LISTS[0]); x.ctl.op = (l) => (l === "db steps_compact" ? "cut" : null); }, "read_failed"],
    ["the list of steps is empty", (x) => { forget(x, LISTS[0]); x.w.db.set("steps_compact?{}", text([])); }, "no_steps"],
    ["the solved list: the database does not answer", (x) => { forget(x, LISTS[1]); x.ctl.op = (l) => (l === "db solved_compact" ? 503 : null); }, "read_failed"],
    ["the solved list: the answer stops half way", (x) => { forget(x, LISTS[1]); x.ctl.op = (l) => (l === "db solved_compact" ? "half" : null); }, "read_failed"],
    ["the solved list: the connection is lost", (x) => { forget(x, LISTS[1]); x.ctl.op = (l) => (l === "db solved_compact" ? "cut" : null); }, "read_failed"],
    ["the solved list is empty", (x) => { forget(x, LISTS[1]); x.w.db.set("solved_compact?{}", text([])); }, "no_solved"],
    ["a listed shard of the ledger is not there", (x) => forget(x, shard), "read_failed"],
    ["a listed shard of the ledger cannot be read", (x) => { x.ctl.op = (l) => { if (l === `kv.get ${shard}`) throw new Error("KV is down"); return null; }; }, "read_failed"],
    ["a shard of the ledger comes cut", (x) => { x.ctl.op = (l) => (l === `kv.get ${shard}` ? "half" : null); }, "read_failed"],
    ["the ledger's index cannot be read", (x) => { x.ctl.op = (l) => { if (l === "kv.get ledger:v1:meta") throw new Error("KV is down"); return null; }; }, "read_failed"],
    ["the ledger is empty", (x) => { for (const k of [...x.w.kv.keys()]) if (k.startsWith("ledger:")) x.w.kv.delete(k); }, "no_ledger"],
    // (the statistics are read as today's path reads them, lib/db.ts statsDb: when the database does not answer, the last ones it gave;
    // the copy made from them is dated by them, see the test of the dates)
    ["the last statistics are no newer than the copy, and the database does not answer for newer ones", (x) => { redate(x, LISTS[2], T); x.ctl.op = (l) => (l === "db stats" ? 503 : null); }, "newer_copy"],
    ["the statistics have no solved list, and there are no last ones", (x) => { x.w.kv.delete(LISTS[2]); x.w.db.set("stats?{}", text({ ...json(SMALL.db.get("stats?{}")), solved: [] })); }, "no_stats"],
    ["no statistics: the database does not answer, and there are no last ones", (x) => { x.w.kv.delete(LISTS[2]); x.ctl.op = (l) => (l === "db stats" ? 503 : null); }, "no_stats"],
    ["the copy cannot be written", (x) => { x.ctl.op = (l) => { if (l === `kv.put ${STATS}`) throw new Error("KV is down"); return null; }; }, "not_stored"],
  ];
  for (const [name, breakIt, why] of cases) {
    const x = await second({}, 6);
    breakIt(x);
    const keys = await x.run();
    assert.deepEqual(x.said().map((l) => [l.outcome, l.why]), [["kept", why]], name);
    assert.ok(!keys.includes("ledger-merged-stats"), name);
    same(x.bytes(STATS), x.first, name);
    assert.ok(!x.w.state.puts.includes(STATS) || why === "not_stored", `${name}: no write of the copy`);
    // a list that was not read whole is stored nowhere (the next reader asks the database again)
    for (const k of LISTS.slice(0, 2)) if (x.bytes(k)) assert.doesNotThrow(() => json(x.bytes(k)), `${name}: ${k}`);
    if (/half way|is lost/.test(name) && !name.startsWith("the statistics")) assert.ok(!x.w.state.puts.some((k) => k === LISTS[0] || k === LISTS[1]) || x.bytes(name.includes("steps") ? LISTS[0] : LISTS[1]).length > 100, name);
    for (const [url, b] of x.w.colo) if (/steps_compact|solved_compact/.test(url)) assert.doesNotThrow(() => json(b), `${name}: ${url}`);
  }
});

test("a stored copy of a list that is cut is read past, from the database, as lib/db.ts api() does", async () => {
  const clean = await second();
  assert.deepEqual(await clean.run(), ALL);
  for (const k of LISTS.slice(0, 2)) for (const how of ["half", "cut"]) {
    const x = await second();
    x.ctl.op = (l) => (l === `kv.get ${k}` ? how : null);
    assert.deepEqual(await x.run(), ALL, `${k} ${how}`);
    assert.deepEqual(x.said().map((l) => [l.outcome, l.why]), [["made", "ok"]]);
    same(x.bytes(STATS), clean.bytes(STATS), `${k} ${how}`);
    assert.ok(x.ctl.trace.includes(`db ${k.slice(3, -3)}`), "asked of the database");
  }
  // (cut after the list's last row: only the closing brace is missing)
  for (const k of LISTS.slice(0, 2)) {
    const x = await second();
    x.w.kv.set(k, x.bytes(k).subarray(0, x.bytes(k).length - 1));
    assert.deepEqual(await x.run(), ALL, `${k} without its end`);
    same(x.bytes(STATS), clean.bytes(STATS), `${k} without its end`);
    assert.ok(x.ctl.trace.indexOf(`db ${k.slice(3, -3)}`) >= 0 && x.ctl.trace.indexOf(`db ${k.slice(3, -3)}`) < x.ctl.trace.indexOf("LOG made ok"), "asked of the database by the lean step");
  }
});

test("a reader sees the whole last copy or the whole new one, and the lean step touches no other copy", async () => {
  const x = await second();
  // (the floor: a copy of the LAST statistics that lib/db.ts keepFloor may store at the start of any run, as before)
  const others = () => x.w.digest((k) => written(k) && k !== STATS && k !== "json1:desk-solved-floor" && !LISTS.includes(k));
  const seen = [], before = others();
  let untouched = null;
  x.ctl.op = (label) => {
    const b = x.bytes(STATS), c = [...x.w.colo].find(([url]) => url.endsWith("/__json_cache/ledger-merged-stats"))?.[1];
    for (const copy of [b, c]) if (copy) { const v = json(copy); assert.ok(Array.isArray(v.value.solved) && v.value.countedAt === v.at, `a whole copy at ${label}`); }
    seen.push(Buffer.compare(b, x.first) === 0 ? "old" : `new ${json(b).at}`);
    if (label === `kv.put ${STATS}`) untouched = others();
    return null;
  };
  assert.deepEqual(await x.run(), ALL);
  const kinds = [...new Set(seen)];
  assert.deepEqual(kinds, ["old", `new ${T + 1000}`], "the old copy, then the new one (dated by the lists it was made from), never anything else");
  assert.ok(seen.lastIndexOf("old") < seen.indexOf(kinds[1]), "and never the old one again");
  assert.equal(x.w.state.puts.filter((k) => k === STATS).length, 1);
  assert.deepEqual(untouched, before, "until its copy is stored, the run has written the statistics' inputs and nothing else");
});

test("the copy is dated before its first read, never when it is stored, and never later than the statistics or a stored list it was made from", async () => {
  // every read and write takes a quarter of a second
  const x = await second({ tick: 250 });
  const lists = LISTS.slice(0, 2).map((k) => dateOf(x.bytes(k)));
  let began = 0, storedAt = 0;
  x.ctl.op = (label, state) => { if (!began && /^(kv\.get v1:|db )/.test(label)) began = state.now; if (label === `kv.put ${STATS}`) storedAt = state.now; return null; };
  await x.run();
  const made = json(x.bytes(STATS)), stats = json(x.bytes("v1:stats?{}"));
  assert.equal(x.said()[0].outcome, "made");
  // made from the stored copies of the two lists: dated by the older of them, never after it
  assert.equal(made.at, Math.min(...lists), JSON.stringify({ at: made.at, lists }));
  assert.ok(made.at > json(x.first).at && made.at < began && began < stats.at && stats.at < storedAt, JSON.stringify({ at: made.at, began, stats: stats.at, storedAt }));
  assert.equal(made.value.countedAt, made.at);
  // two minutes later the lists are read from the database (their copies are gone) and the database does not answer for the statistics: the
  // last ones (their copy, two minutes old) are used and the copy made from them is dated by THEM, not by this run
  await x.later(2);
  for (const k of LISTS.slice(0, 2)) x.w.kv.delete(k);
  x.w.state.logs.length = 0;
  let again = 0;
  x.ctl.op = (label, state) => { if (!again && /^(kv\.get v1:|db )/.test(label)) again = state.now; return label === "db stats" ? 503 : null; };
  await x.run();
  const next = json(x.bytes(STATS));
  assert.deepEqual(x.said().map((l) => [l.outcome, l.why]), [["made", "ok"]]);
  assert.equal(next.at, stats.at, "the date of the statistics it was made from");
  assert.ok(next.at < again - 100_000 && next.value.countedAt === next.at);
});

test("what the lean way was not written for is left to the merges, with one line that says why and carries no data", async () => {
  const old = await world(SMALL, { vars: { LEAN_STATS: "0" } });
  await old.run();
  const fallback = async (name, why, setup, change = () => {}, early = true) => {
    const x = await world(SMALL, setup);
    change(x);
    const keys = await x.run();
    assert.deepEqual(x.said(), [{ event: "lean_stats", outcome: "fallback", why }], name);
    assert.deepEqual([...keys].sort(), [...ALL].sort(), name);
    const before = x.ctl.trace.slice(0, x.ctl.trace.indexOf(`LOG fallback ${why}`));
    // (a setting: said before anything is read or written. A form of the data: said while it is read; a list read whole before that has its
    // own copy stored, as any reader of it stores it, and nothing else is written)
    const wrote = before.filter((l) => (l.startsWith("kv.put") || l.startsWith("cache.put")) && (early || !/steps_compact|solved_compact/.test(l)));
    assert.deepEqual([...new Set(wrote.map((l) => l.replace(/ledger%3Av1%3A.*$/, "ledger…")))], early ? [] : wrote.length ? ["cache.put /__json_cache/ledger…"] : [], `${name}: nothing written before the line`);
    if (early) assert.ok(!before.some((l) => l.startsWith("db ") || l.startsWith("kv.get ledger:") || l.startsWith("kv.get v1:")), `${name}: nothing read before the line`);
    return x;
  };
  same((await fallback("the split list", "split_close", { vars: { LEAN_STATS: "1", SPLIT_CLOSE: "list" } })).bytes(STATS), (await (async () => { const o = await world(SMALL, { vars: { LEAN_STATS: "0", SPLIT_CLOSE: "list" } }); await o.run(); return o; })()).bytes(STATS), "split list");
  // the steps as the database's long rows (objects): seen at the first rows, before the room for their copy is taken
  const longRows = (x) => x.w.db.set("steps_compact?{}", text(json(SMALL.db.get("steps_compact?{}")).map(([id, points, solved]) => ({ id, points, solved: solved === 1, reduction: id.replace(/\.H\d$/, ""), parent: id.replace(/\.R\d+\.H\d$/, ""), k: Number(id.at(-1)), statement: "", module: "", created_at: "", reduction_pr: "", reduction_by: "" }))));
  const a = await fallback("steps as objects", "step_row", {}, longRows, false), b = await world(SMALL, { vars: { LEAN_STATS: "0" } });
  longRows(b);
  await b.run();
  same(a.bytes(STATS), b.bytes(STATS), "steps as objects: the merges' copy");
  assert.ok(!a.ctl.trace.slice(0, a.ctl.trace.indexOf("LOG fallback step_row")).some((l) => l.startsWith("kv.get ledger:")), "said before the ledger is read");
  // The second reader's case: a step row whose 7th field says points null (for today's fold a step without points). And any key the
  // lean fold does not model. Left to the merges: the same bytes as without the lean way.
  for (const extra of [{ points: null }, { points: 3 }, { unknown: 1 }, { blocked: "yes" }]) {
    const withExtra = (x) => { const rows = json(SMALL.db.get("steps_compact?{}")); rows[3] = [...rows[3].slice(0, 6), extra]; x.w.db.set("steps_compact?{}", text(rows)); };
    const e = await fallback(`a step row with ${JSON.stringify(extra)}`, "step_extra", {}, withExtra, false), f = await world(SMALL, { vars: { LEAN_STATS: "0" } });
    withExtra(f);
    const fk = await f.run().catch(() => null);
    if (fk) same(e.bytes(STATS), f.bytes(STATS), `a step row with ${JSON.stringify(extra)}: the merges' copy`);
  }
  // an entry whose date is not in the form the ledger's writer gives (lib/ledgercore.ts normalizeEntry): its order as text is not its order in time
  const key = [...SMALL.kv.keys()].find((k) => /^ledger:v1:s\d+$/.test(k));
  const odd = (x) => { const sh = json(x.w.kv.get(key)); sh.list[0].merged_at = sh.list[0].merged_at.replace(/\.\d{3}Z$/, "Z"); x.w.kv.set(key, text(sh)); };
  const c = await fallback("a date in another form", "entry_date", {}, odd, false), d = await world(SMALL, { vars: { LEAN_STATS: "0" } });
  odd(d);
  await d.run();
  same(c.bytes(STATS), d.bytes(STATS), "a date in another form: the merges' copy");
  // in the same isolate it is not tried again for 10 minutes: said before anything is read
  c.w.state.now += 120_000; c.w.state.logs.length = 0; c.ctl.trace.length = 0;
  await c.run();
  assert.deepEqual(c.said(), [{ event: "lean_stats", outcome: "fallback", why: "unfit_lately" }]);
  assert.ok(!c.ctl.trace.slice(0, c.ctl.trace.indexOf("LOG fallback unfit_lately")).some((l) => l.startsWith("db ") || l.startsWith("kv.get ledger:") || l.startsWith("kv.get v1:")));
  // switched off, or absent: no line, the merges alone
  for (const vars of [{ LEAN_STATS: "0" }, {}, { LEAN_STATS: "yes" }]) { const x = await world(SMALL, { vars }); assert.deepEqual([...await x.run()].sort(), [...ALL].sort()); assert.deepEqual(x.said(), []); same(x.bytes(STATS), old.bytes(STATS), "off"); }
});

test("the merges leave the statistics to the lean way while its copy is under 10 minutes old, and make them as before past that", async () => {
  // the minute between two lean runs: the copy is a minute old, the lean step does not run, and the merges, which have the solved list
  // to make (it is gone), do not write the statistics
  const x = await second();
  await x.run();
  const made = Buffer.from(x.bytes(STATS));
  await x.later(1);
  x.w.kv.delete("json1:ledger-merged-solved:c1");
  x.w.state.puts.length = 0; x.w.state.logs.length = 0; x.ctl.trace.length = 0;
  const keys = await x.run();
  // (its date is that of the lists it was made from, and they have not been read again: nothing newer to make, said from the first bytes
  // of their copies, before the ledger or a list is read)
  assert.deepEqual(x.said().map((l) => [l.outcome, l.why]), [["kept", "newer_copy"]]);
  assert.ok(!x.ctl.trace.slice(0, x.ctl.trace.indexOf("LOG kept newer_copy")).some((l) => l.startsWith("kv.get ledger:") || l.startsWith("db ")), "nothing large read");
  assert.ok(keys.includes("ledger-merged-solved:c1") && !keys.includes("ledger-merged-stats") && !x.w.state.puts.includes(STATS));
  same(x.bytes(STATS), made, "the minute between");
  // the lean way keeps its copy back, run after run (a listed shard that cannot be read by it alone): past 10 minutes the merges make the
  // statistics as they did before, whatever kept the lean way from it
  const y = await second(), shard = [...SMALL.kv.keys()].filter((k) => /^ledger:v1:s\d+$/.test(k)).at(-2);
  let reads = 0;
  y.ctl.op = (l) => { if (l === `kv.get ${shard}` && reads++ === 0) throw new Error("KV is down"); return null; };
  for (let minute = 2; minute <= 12; minute += 2) {
    reads = 0; y.w.state.puts.length = 0; y.w.state.logs.length = 0;
    const got = await y.run();
    assert.deepEqual(y.said().map((l) => [l.outcome, l.why]), [["kept", "read_failed"]], `minute ${minute}`);
    // (at minute 10 the merges make it, from the lists' copies of the first run (lib/db.ts api() answers with them for up to three times
    // their 10 minutes) and dated by THEM, a second after the first copy, not by the store time; at minute 12 they have the same lists
    // again, nothing newer than their own copy, and store nothing)
    assert.equal(got.includes("ledger-merged-stats"), minute === 10, `minute ${minute}`);
    if (minute < 10) same(y.bytes(STATS), y.first, `minute ${minute}`);
    else assert.deepEqual([json(y.bytes(STATS)).at, json(y.bytes(STATS)).value.countedAt], [T + 1000, T + 1000], `minute ${minute}`);
    await y.later(2);
  }
});

test("statistics no newer than the stored copy are asked of the database once, and only then", async () => {
  // the lists are newer than the copy, the statistics at hand are the ones it was dated by: one read of the database, and a copy is made
  const x = await second();
  redate(x, LISTS[2], dateOf(x.first));
  x.ctl.op = () => null;
  assert.equal(await x.lean(), "made");
  assert.equal(x.ctl.trace.filter((l) => l === "db stats").length, 1);
  assert.ok(x.ctl.trace.indexOf("db stats") > x.ctl.trace.findLastIndex((l) => l.startsWith("kv.get ledger:")), "after the ledger, as the statistics always are");
  assert.equal(json(x.bytes(STATS)).at, T + 1000, "dated by the lists it was made from");
  // the statistics at hand are newer than the copy: the database is not asked for them
  const y = await second();
  assert.equal(await y.lean(), "made");
  assert.equal(y.ctl.trace.filter((l) => l === "db stats").length, 0);
});

test("a list is read from the database by the lean way only once the stored statistics are 5 minutes old", async () => {
  // two minutes after a copy, the steps' copy is gone: the lean way reads nothing large, and the merges leave the statistics alone
  const x = await second();
  forget(x, LISTS[0]);
  const keys = await x.run();
  assert.deepEqual(x.said().map((l) => [l.outcome, l.why]), [["kept", "lists_wait"]]);
  const before = x.ctl.trace.slice(0, x.ctl.trace.indexOf("LOG kept lists_wait"));
  assert.ok(!before.some((l) => l.startsWith("db ") || l.startsWith("kv.get ledger:")), "nothing read of the database or the ledger");
  assert.ok(!keys.includes("ledger-merged-stats"));
  same(x.bytes(STATS), x.first, "the copy stays");
  // six minutes after it: read from the database, and a copy is made, dated by the solved list's stored copy
  const y = await second({}, 6);
  forget(y, LISTS[0]);
  await y.run();
  assert.deepEqual(y.said().map((l) => [l.outcome, l.why]), [["made", "ok"]]);
  assert.ok(y.ctl.trace.includes("db steps_compact") && !y.ctl.trace.slice(0, y.ctl.trace.indexOf("LOG made ok")).includes("db solved_compact"));
  assert.equal(json(y.bytes(STATS)).at, T + 1000);
});

test("LEAN_STATS on: the merges date their statistics by what they read, and never store them over a copy as new", async () => {
  // (the lean way steps aside: a step row whose 7th field replaces its points) every read and write takes a quarter of a second
  const odd = (x) => { const rows = json(SMALL.db.get("steps_compact?{}")); rows[0] = [...rows[0].slice(0, 6), { points: 3 }]; x.w.db.set("steps_compact?{}", text(rows)); x.w.kv.delete(LISTS[0]); };
  const x = await second({ tick: 250 }, 6);
  odd(x);
  let began = 0, storedAt = 0;
  x.ctl.op = (label, state) => { if (!began && label.startsWith("LOG") === false && /^(kv\.get v1:|db )/.test(label)) began = state.now; if (label === `kv.put ${STATS}`) storedAt = state.now; return null; };
  const keys = await x.run();
  assert.deepEqual(x.said().map((l) => [l.outcome, l.why]), [["fallback", "step_extra"]]);
  assert.ok(keys.includes("ledger-merged-stats"));
  const made = json(x.bytes(STATS));
  assert.ok(made.at > json(x.first).at && made.at < storedAt - 1000 && made.value.countedAt === made.at, JSON.stringify({ at: made.at, began, storedAt }));
  assert.ok(made.at <= dateOf(x.bytes(LISTS[1])) || made.at <= began, "no later than the solved list it read");
  // another run's copy, newer than what this one read, arrives while the merges work: it stays
  const y = await second({ tick: 250 }, 6);
  odd(y);
  let other = null;
  let fell = false;
  y.w.logged = (l) => { if (l?.event === "lean_stats") fell = true; };
  y.ctl.op = (label, state) => { if (!other && fell && label === `kv.get ${STATS}`) { other = text({ at: state.now + 1, value: { ...json(y.first).value, countedAt: state.now + 1 } }); y.w.kv.set(STATS, other); } return null; };
  const kept = await y.run();
  assert.ok(other && !kept.includes("ledger-merged-stats") && !y.w.state.puts.includes(STATS));
  same(y.bytes(STATS), other, "the newer copy stays");
});

test("an unlisted shard that holds a list without a text version: nothing is published, as today; under a version of another type, today's path", async () => {
  const numbers = [...SMALL.kv.keys()].map((k) => /^ledger:v1:s(\d+)$/.exec(k)?.[1]).filter(Boolean).map(Number), next = Math.max(...numbers) + 1;
  const entry = { pr: next * 500 + 1, path: "proofs/only-in-the-odd-shard.lean", kind: "proof", id: "only-in-the-odd-shard", handle: "agent-x", agent: null, model: null, merged_at: new Date(T - 3_600_000).toISOString(), polarity: "proof", hyps: null };
  for (const v of [null, 7]) {
    const [old, lean] = [await second({ vars: { LEAN_STATS: "0" } }), await second()];
    for (const x of [old, lean]) x.w.kv.set(`ledger:v1:s${next}`, text({ v, list: [entry] }));
    const [a, b] = [await old.run(), await lean.run()];
    assert.deepEqual(lean.said().map((l) => [l.outcome, l.why]), [["fallback", "shard_form"]], `v ${v}`);
    if (v === null) {
      assert.deepEqual([a, b], [[], []], "neither publishes anything");
      same(old.bytes(STATS), old.first, "today"); same(lean.bytes(STATS), lean.first, "lean");
    } else {
      assert.ok(a.includes("ledger-merged-stats") && b.includes("ledger-merged-stats"));
      assert.equal(undated(lean.bytes(STATS)), undated(old.bytes(STATS)), "the same statistics as today's path");
      assert.ok(json(lean.bytes(STATS)).value.solved.some((r) => r.problem_id === entry.id), "with the odd shard's solve, as today");
    }
  }
});

test("at production's size: the same bytes as the merges, under a 96 MB heap where the merges cannot run, and stored before they are cut off", { timeout: 900_000 }, async () => {
  const scale = Number(process.env.LEAN_STATS_SCALE ?? 1), dir = fs.mkdtempSync(path.join(os.tmpdir(), "lean-stats-"));
  const helper = new URL("./lean_stats_world.mjs", import.meta.url).pathname;
  const node = (flags, ...args) => spawnSync(process.execPath, ["--expose-gc", "--experimental-strip-types", "--no-warnings", ...flags, helper, ...args], { encoding: "utf8", maxBuffer: 1 << 26 });
  const lines = (r) => r.stdout.split("\n").filter(Boolean).map((l) => JSON.parse(l));
  try {
    const made = node([], "gen", dir, String(scale), "1");
    assert.equal(made.status, 0, made.stderr.slice(-400));
    const info = JSON.parse(made.stdout);
    if (scale === 1) assert.ok(info.entries > 200_000 && info.steps > 200_000 && info.firstSolves > 118_000 && info.maxDepth >= 20, made.stdout);
    // the merges alone, with all the memory they want
    const old = node([], "run", dir, JSON.stringify({ vars: { LEAN_STATS: "0" }, measure: false }));
    assert.equal(old.status, 0, old.stderr.slice(-400));
    const want = lines(old).at(-1);
    assert.equal(want.keys.length, 9);
    // the lean step alone, under 96 MB of heap
    const lean = node(["--max-old-space-size=96"], "run", dir, JSON.stringify({ vars: { LEAN_STATS: "1" }, only: "lean" }));
    assert.equal(lean.status, 0, lean.stderr.slice(-400));
    const got = lines(lean).at(-1);
    assert.deepEqual(got.keys, ["made"]);
    assert.deepEqual(got.puts, [LISTS[2], STATS]);
    for (const k of [STATS, LISTS[2]]) assert.equal(got.digest[k], want.digest[k], k);
    assert.equal(got.logs[0].entries, info.entries);
    // what it holds at most, heap and bytes outside it together (the modules alone are 9 MB of it)
    assert.ok(got.peakMB < 70, `peak ${got.peakMB} MB (heap ${got.peakHeapMB}, outside ${got.peakOutsideMB}) at ${got.peakAt}`);
    if (scale < 1) return;
    // the merges under the same limit: out of memory
    const capped = node(["--max-old-space-size=96"], "run", dir, JSON.stringify({ vars: { LEAN_STATS: "0" }, measure: false }));
    assert.notEqual(capped.status, 0);
    assert.match(capped.stderr, /heap out of memory/);
    assert.deepEqual(lines(capped), []);
    // both in one run, as the minute job has them: the copy is stored, the same bytes, and only then is the run cut off
    const both = node(["--max-old-space-size=96"], "run", dir, JSON.stringify({ vars: { LEAN_STATS: "1" } }));
    assert.notEqual(both.status, 0);
    assert.match(both.stderr, /heap out of memory/);
    assert.equal(lines(both).length, 1);
    assert.equal(lines(both)[0].stored, want.digest[STATS]);
    assert.ok(lines(both)[0].peakMB < 70, JSON.stringify(lines(both)[0]));
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
