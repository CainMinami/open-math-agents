// (LIST_PARTS) The merged solved list stored in parts (lib/listparts.ts), by the lean way (lib/leansolved.ts), and read from them.
// One copy of the whole list was 17.8 of the 20 million characters a stored copy may have on 1 Jan 2027.
//  - The parts are the list: their rows, one after the other, are the one copy's rows byte for byte, and every reader (one problem's
//    rows, the rows of some ids or people, the whole list, the rows found in bytes) answers exactly what it answers from the one copy.
//  - A reader of one problem reads the parts that have its rows and no other; it never reads the one copy, and nothing is built.
//  - A reader never sees two lists mixed: parts first, under keys that carry the list's date and a word of the attempt, the index
//    last; a write that fails leaves the list before readable and whole; a part of another date, or a missing one, is refused (never
//    a shorter list); two attempts whose lists have the same date never write the same key.
//  - An isolate keeps one form of the list, its parts or its one copy, never both.
//  - The list's rules stay: dated from what was read, never stored over a newer copy (the index counts), never with fewer rows.
//  - The switch: on over a site that only has the one copy, off again after it was on, an index left from before: no reader is
//    without a list. Past the length a copy may have, the parts are the only copy and the one text is not even made.
//  - An attempt that stalls while it stores its parts looks once more just before its index: it writes nothing over a list stored
//    meanwhile (a newer index, one of the same date, or a newer one copy).
//  - Off ("0", absent, anything but "1"): no key of the parts is read or written, and a whole run is the same reads, writes and bytes.
//  - As shipped (cloudflare.config.ts): "1" or "0", and on only with the lean way on, the only writer of the parts.
// Run: node --experimental-strip-types --no-warnings --test tests/list-parts.test.mjs   (Node 22.6+; about 15 seconds)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { generate, install, installWorld, makeWorld, settle, written } from "./lean_stats_world.mjs";

install();
const LIST = "json1:ledger-merged-solved:c1", INDEX = `${LIST}:parts`, PART = `${LIST}:part:`, MARK = "lean-solved:tried";
const LISTS = ["v1:steps_compact?{}", "v1:solved_compact?{}"];
const PER = 300;
const LEAN = { LEAN_STATS: "1", LEAN_SOLVED: "1" }, ON = { ...LEAN, LIST_PARTS: "1", LIST_PART_ROWS: String(PER) };
const SMALL = await generate(0.02, 1); // (4,300 entries, about 2,500 rows)
const T = SMALL.info.T1 + 660_000;
let isolates = 0;
async function world(data, { vars = ON, now = T } = {}) {
  const ctl = { op: () => null, trace: [] };
  const w = makeWorld({ kv: new Map(data.kv), db: new Map(data.db), info: data.info }, { now, vars, op: (label, state) => { ctl.trace.push(label); return ctl.op(label, state); } });
  // (a read of a key's first bytes, as a stream, is not a read of the key whole: kept apart)
  const get = w.env.DESK_KV.get;
  w.env.DESK_KV.get = (k, o) => { if ((typeof o === "string" ? o : o?.type) !== "stream") ctl.whole.push(k); return get(k, o); };
  ctl.whole = [];
  // (how long each key is kept, as given to the store)
  const put = w.env.DESK_KV.put;
  w.env.DESK_KV.put = (k, v, o) => { ctl.kept.set(k, o?.expirationTtl); return put(k, v, o); };
  ctl.kept = new Map();
  installWorld(w);
  let lib = await import(`../lib/db.ts?p=${++isolates}`);
  const x = { w, ctl, bytes: (k) => w.kv.get(k) };
  x.lean = async () => { installWorld(w); const how = await lib.leanSolvedCopy(); await settle(); return how; };
  x.run = async () => { installWorld(w); const keys = await lib.renewLedgerMerges(); await settle(); return keys; };
  /** Later, in a fresh isolate of another data centre. */
  x.later = async (minutes) => { w.state.now += minutes * 60_000; w.colo.clear(); lib = await import(`../lib/db.ts?p=${++isolates}`); w.state.puts.length = 0; w.state.logs.length = 0; ctl.trace.length = 0; ctl.whole.length = 0; };
  /** A visitor's isolate: fresh modules; the data centre's cache as it is (or empty: another data centre). */
  /** (with a list of steps under its ten minutes, as the site has: /api/solved's ETag is made of both lists' dates) */
  x.visitor = async (far = true) => {
    w.kv.set(LISTS[0], Buffer.concat([Buffer.from(`{"at":${w.state.now - 1000},"value":`), data.db.get("steps_compact?{}"), Buffer.from("}")]));
    if (far) w.colo.clear(); ctl.trace.length = 0; ctl.whole.length = 0; installWorld(w);
    return import(`../lib/db.ts?p=${++isolates}`);
  };
  x.said = () => w.state.logs.filter((l) => l.event === "lean_solved").map((l) => [l.outcome, l.why]);
  x.vars = (more) => { Object.assign(w.env, more); };
  return x;
}
const json = (b) => JSON.parse(b.toString("utf8"));
const dateOf = (b) => Number(/^\{"at":(\d+)/.exec(b.subarray(0, 40).toString("latin1"))[1]);
const redate = (x, key, at) => { const b = x.bytes(key), head = /^\{"at":\d+/.exec(b.subarray(0, 40).toString("latin1"))[0]; x.w.kv.set(key, Buffer.concat([Buffer.from(`{"at":${at}`), b.subarray(head.length)])); };
const partKeys = (x) => [...x.w.kv.keys()].filter((k) => k.startsWith(PART));
/** The rows of the list that the index names, from its parts, as text: what the one copy has between its brackets. */
const rowsText = (x) => { const i = json(x.bytes(INDEX)); return i.value.parts.map((p) => { const t = x.bytes(PART + p.k).toString("utf8"); return t.slice(t.indexOf("[") + 1, -2); }).join(","); };
const oneRows = (b) => { const t = b.toString("utf8"); return t.slice(t.indexOf("[") + 1, -2); };
const reads = (x, what) => x.ctl.trace.filter((l) => l.startsWith(`kv.get ${what}`));
const built = (x) => x.ctl.trace.filter((l) => l === "db solved_compact" || l.startsWith("kv.get ledger:"));
/** What the readers of the list answer, each as plain data with the date its rows carry. fresh: also the readers that take a copy
 * under five minutes old only (past that they build the list, with or without the switch). */
async function answers(lib, ids, handle, fresh = true) {
  const want = new Set(ids), out = {};
  const dated = (rows) => (rows ? { rows: JSON.parse(JSON.stringify(rows)), at: lib.rowsAt(rows) } : null);
  for (const id of ids) {
    if (fresh) out[`near ${id}`] = dated(await lib.getSolvedNear(id));
    out[`near old ${id}`] = dated(await lib.getSolvedNear(id, true));
    const k = await lib.getSolvedNearKept(id);
    out[`near kept ${id}`] = { rows: JSON.parse(JSON.stringify(k.rows)), at: k.at, unread: k.unread, date: lib.rowsAt(k.rows) };
    if (fresh) out[`solution ${id}`] = await lib.getSolution(id);
  }
  if (fresh) out.where = dated(await lib.getSolvedWhere((id) => want.has(id)));
  out.whereOld = dated(await lib.getSolvedWhere((id, h) => want.has(id) || h === handle, true));
  out.keptWhere = dated(await lib.getSolvedKeptWhere((id, h) => want.has(id) || h === handle));
  out.kept = dated(await lib.getSolvedKept((_id, h) => h === handle));
  out.version = await lib.solvedVersion();
  await settle();
  return out;
}
async function wholes(lib, fresh = true) {
  const a = await lib.getSolvedWholeKept(), b = await lib.getSolvedForPage(), c = fresh ? await lib.getSolvedWhole() : null;
  await settle();
  return { kept: JSON.stringify(a), keptAt: lib.rowsAt(a), page: JSON.stringify(b), pageAt: lib.rowsAt(b), whole: JSON.stringify(c), same: a === b };
}

/** One more proof is merged: a new entry in the ledger, which is read anew and is not in the list's date. */
function oneMoreProof(x) {
  const dates = json(SMALL.db.get("solved_compact?{}")).map((r) => r[7]).sort(), when = dates[Math.floor(dates.length * 0.35)];
  const meta = json(x.bytes("ledger:v1:meta")), last = Object.keys(meta.shards).map(Number).sort((a, b) => b - a)[0], shard = json(x.bytes(`ledger:v1:s${last}`));
  const pr = Math.max(...shard.list.map((e) => e.pr)) + 1;
  assert.equal(Math.floor(pr / 1000), last, "room in the last shard");
  shard.list.push({ pr, path: "proofs/oeis-a999999.lean", kind: "proof", id: "oeis-a999999", handle: shard.list[0].handle, agent: null, model: null, merged_at: when, polarity: "proof", hyps: null });
  shard.v = `${shard.v}x`; meta.shards[String(last)] = { n: shard.list.length, v: shard.v }; meta.count += 1;
  x.w.kv.set(`ledger:v1:s${last}`, Buffer.from(JSON.stringify(shard))); x.w.kv.set("ledger:v1:meta", Buffer.from(JSON.stringify(meta)));
}

// ---- the pure part ----
const P = await import("../lib/listparts.ts");
const { RowBytes, listBody, listSplit, mergedOrder } = await import("../lib/leansolved.ts");
const { nearRows, pickRows, nearKey } = await import("../lib/nearrows.ts");
const { sharedText } = await import("../lib/edgecache.ts");

test("the sizes of the parts are counted from the list's end: a new row changes the first part only", () => {
  assert.deepEqual(P.partSizes(0, 5), []);
  assert.deepEqual(P.partSizes(1, 5), [1]);
  assert.deepEqual(P.partSizes(5, 5), [5]);
  assert.deepEqual(P.partSizes(6, 5), [1, 5]);
  assert.deepEqual(P.partSizes(17, 5), [2, 5, 5, 5]);
  for (let n = 1; n < 200; n++) for (const per of [1, 2, 7, 50]) {
    const s = P.partSizes(n, per);
    assert.equal(s.reduce((a, b) => a + b, 0), n);
    assert.ok(s[0] >= 1 && s[0] <= per && s.slice(1).every((c) => c === per), `${n} by ${per}`);
    assert.deepEqual(P.partSizes(n + 1, per).slice(s[0] === per ? 1 : 1), s[0] === per ? s : s.slice(1)); // (the parts after the first stay)
  }
  assert.equal(P.partSizes(1_000_000).length, 40);
});

test("which ids a part has: the writer's hash of a row and the reader's hash of an id are the same, for any characters", () => {
  const utf8 = new TextEncoder();
  for (const id of ["oeis-a393217", "X", "a b", "Ève-é", "quote\"d", "back\\slash", "tab\there", "日本語", "emoji-😀", "ctl-\u0001", "lone-\ud800", ""]) {
    for (const full of [id, `${id}.R1.H2`, `${id}.variants.x.y`]) {
      const row = utf8.encode(JSON.stringify([full, "h"]));
      assert.equal(P.nearHashAt(row, 2), P.nearHash(nearKey(full)), JSON.stringify(full));
    }
  }
  assert.notEqual(P.nearHash("oeis-a1"), P.nearHash("oeis-a2"));
  const hashes = Uint32Array.from([5, 0xffffffff, 5, 0, 77, 0x80000000, 77]);
  const near = P.routeOf(hashes);
  assert.deepEqual([...P.routeFrom(near)], [0, 5, 77, 0x80000000, 0xffffffff]);
  assert.equal(P.routeFrom("not base64!"), null);
  assert.equal(P.routeFrom(btoa("abc")), null);
  assert.equal(P.routeFrom(btoa(String.fromCharCode(2, 0, 0, 0, 1, 0, 0, 0))), null, "not sorted: not one of ours");
  for (const t of ["", "abc", "é", "日本語", "😀x😀", "a\u0000b"]) assert.equal(P.charsIn(utf8.encode(t)), t.length, t);
  const index = { v: 1, rows: 3, gen: "1", parts: [{ k: "1.0", rows: 1, chars: 9, bytes: 9, near: P.routeOf(Uint32Array.from([P.nearHash("a")])) }, { k: "1.1", rows: 1, chars: 9, bytes: 9, near: "?" }, { k: "1.2", rows: 1, chars: 9, bytes: 9, near: P.routeOf(Uint32Array.from([P.nearHash("b")])) }] };
  assert.deepEqual(P.partsNear(index, "a"), [0, 1], "a part whose `near` cannot be read is always looked at");
  assert.deepEqual(P.partsNear(index, "b"), [1, 2]);
  assert.deepEqual(P.partsNear(index, "c"), [1]);
});

test("an index of another form is not read", () => {
  const ok = { v: 1, rows: 3, gen: "17", parts: [{ k: "17.0", rows: 1, chars: 10, bytes: 10, near: "" }, { k: "17.1", rows: 2, chars: 18, bytes: 20, near: "" }] };
  assert.equal(P.readIndex(ok), ok);
  for (const bad of [null, [], "x", { ...ok, v: 2 }, { ...ok, rows: 4 }, { ...ok, rows: 0 }, { ...ok, parts: [] }, { ...ok, parts: [ok.parts[0], { ...ok.parts[1], k: "../x" }] },
    { ...ok, parts: [ok.parts[0], { ...ok.parts[1], rows: 2.5 }] }, { ...ok, parts: [ok.parts[0], { ...ok.parts[1], bytes: 0 }] }, { ...ok, parts: [ok.parts[0], { ...ok.parts[1], chars: 21 }] }, { ...ok, parts: [ok.parts[0], { k: "17.1", rows: 2, bytes: 20, near: "" }] }, { ...ok, parts: [ok.parts[0], { ...ok.parts[1], near: 5 }] }, { ...ok, parts: "no" },
    { ...ok, gen: undefined }, { ...ok, gen: "a b" }, { ...ok, gen: "18" } /* (a part of another attempt) */, { ...ok, gen: "1" },
    { v: 1, rows: 1, parts: [{ k: "undefined.0", rows: 1, chars: 9, bytes: 9, near: "" }] } /* (no attempt named) */])
    assert.equal(P.readIndex(bad), null, JSON.stringify(bad));
});

let seed = 7;
const rnd = () => { seed = (seed + 0x6d2b79f5) >>> 0; let t = seed; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const int = (n) => Math.floor(rnd() * n), pick = (a) => a[int(a.length)];
test("random lists: the parts' rows are the one text's rows byte for byte, each part is a copy of its own, and a reader of rows finds in the parts what it finds in the one text", () => {
  const roots = ["oeis-a1", "oeis-a10", "oeis-a1x", "Erdős-7", "mo-236372-c2", "q\"uote", "a.b", "日本", "😀", "x"];
  for (let round = 0; round < 60; round++) {
    const n = 1 + int(round < 10 ? 12 : 400), per = 1 + int(round % 3 ? 40 : 7), rows = new RowBytes(), at = [], all = [];
    for (let i = 0; i < n; i++) {
      const id = pick(roots) + pick(["", "", ".R1.H1", ".R2.H3.R1.H2", ".variants.v"]);
      const r = [id, pick(["alice", "Ève", "b\"ob", null, "x".repeat(int(50))]), pick(["agent", null]), pick(["m", null]), pick([0, 1, "other"]), `g:${int(99999)}`, pick([0, 3, 12.5]), new Date(1.7e12 + int(50) * 1000).toISOString()];
      if (rnd() < 0.2) r.push(pick([null, ["a", "b"], ["[\"x\"],[\"", "]],[[\""]]));
      all.push(r); rows.add(JSON.stringify(r)); at.push(r[7]);
    }
    const order = rnd() < 0.5 ? null : mergedOrder(at, 0), date = 1_700_000_000_000 + round; // (as they came, or newest first)
    const split = listSplit(rows, order, date, per), parts = split.sizes.map((_, i) => split.make(i));
    const one = Buffer.from(listBody(rows, order, date).body).toString("utf8"), whole = sharedText(one);
    assert.equal(split.rows, n);
    assert.deepEqual(split.sizes.map((s) => s.rows), P.partSizes(n, per));
    const texts = parts.map((p, i) => { const t = Buffer.from(p.body).toString("utf8"); assert.deepEqual([p.body.length, p.chars], [split.sizes[i].bytes, t.length]); return t; });
    for (const [i, t] of texts.entries()) {
      assert.ok(t.startsWith(`{"at":${date},"value":[`) && t.endsWith("]}"));
      assert.equal(JSON.parse(t).value.length, split.sizes[i].rows);
      assert.equal(JSON.stringify(JSON.parse(t)), t, "exactly what JSON.stringify writes");
    }
    assert.equal(texts.map((t) => t.slice(t.indexOf("[") + 1, -2)).join(","), one.slice(one.indexOf("[") + 1, -2), `round ${round}: the same rows in the same order`);
    // one problem's rows: from the parts that `near` names, and only those have any
    const index = { v: 1, rows: n, gen: String(date), parts: parts.map((p, i) => ({ k: `${date}.${i}`, ...split.sizes[i], chars: p.chars, near: p.near })) };
    assert.equal(P.readIndex(index), index);
    for (const root of [...roots, "nobody", "oeis-a"]) {
      const key = nearKey(root), want = nearRows(whole, key).rows, named = P.partsNear(index, key), got = [];
      for (const [i, t] of texts.entries()) {
        const found = nearRows(sharedText(t), key).rows;
        if (!named.includes(i)) assert.equal(found.length, 0, `round ${round}: a part that is not named has no row of ${root}`);
        else got.push(...found);
      }
      assert.deepEqual(got, want, `round ${round}: near ${root}`);
    }
    const keep = (id, h) => id.startsWith("oeis") || h === "Ève";
    assert.deepEqual(texts.flatMap((t) => pickRows(sharedText(t), keep)), pickRows(whole, keep), `round ${round}: picked rows`);
  }
});

// ---- the stores ----
test("the lean step stores the parts, then the index, then the one copy with the same bytes as without the switch; every part carries the list's date", async () => {
  const off = await world(SMALL, { vars: LEAN }), on = await world(SMALL);
  assert.equal(await off.lean(), "made");
  assert.equal(await on.lean(), "made");
  assert.deepEqual(on.said(), [["made", "ok"]]);
  const index = json(on.bytes(INDEX)), rows = SMALL.info.dbSolved + SMALL.info.ledgerOnly, n = Math.ceil(rows / PER);
  assert.ok(n >= 5, `${n} parts`);
  assert.equal(index.at, T);
  assert.deepEqual([index.value.v, index.value.rows, index.value.parts.length], [1, rows, n]);
  // the keys: the list's date, a word of this attempt, the part's number
  assert.match(index.value.gen, new RegExp(`^${T}\\.[0-9a-z]{20,30}$`));
  assert.deepEqual(index.value.parts.map((p) => p.k), Array.from({ length: n }, (_, i) => `${index.value.gen}.${i}`));
  // the order of the writes: the mark, every part, the index that names them, the one copy
  assert.deepEqual(on.w.state.puts.filter(written), [MARK, ...index.value.parts.map((p) => PART + p.k), INDEX, LIST]);
  assert.ok(Buffer.compare(on.bytes(LIST), off.bytes(LIST)) === 0, "the one copy: the same bytes as without the switch");
  assert.equal(rowsText(on), oneRows(off.bytes(LIST)), "the parts' rows are the one copy's");
  for (const p of index.value.parts) {
    const b = on.bytes(PART + p.k);
    assert.deepEqual([dateOf(b), b.length, b.toString("utf8").length, json(b).value.length], [T, p.bytes, p.chars, p.rows]);
  }
  assert.deepEqual(index.value.parts.map((p) => p.rows), P.partSizes(rows, PER));
  // kept as long as the one copy (5 minutes and 6 hours); the parts 10 minutes longer than the index that names them
  assert.deepEqual([on.ctl.kept.get(LIST), on.ctl.kept.get(INDEX), ...new Set(index.value.parts.map((p) => on.ctl.kept.get(PART + p.k)))], [21_900, 21_900, 22_500]);
  assert.equal(off.ctl.kept.get(LIST), 21_900);
  // the data centre has them too
  const colo = [...on.w.colo.keys()].map((u) => decodeURIComponent(new URL(u).pathname)).filter((u) => u.includes("solved"));
  assert.deepEqual(colo.sort(), ["ledger-merged-solved:c1", "ledger-merged-solved:c1:parts", ...index.value.parts.map((p) => `ledger-merged-solved:c1:part:${p.k}`)].map((k) => `/__json_cache/${k}`).sort());
  // without the switch no key of the parts exists
  assert.deepEqual([...off.w.kv.keys()].filter((k) => k.includes(":part")), []);
  assert.deepEqual(off.w.state.puts.filter(written), [MARK, LIST]);
});

test("every reader answers from the parts what it answers from the one copy; one problem's rows cost the index and the parts that have them", async () => {
  const off = await world(SMALL, { vars: LEAN }), on = await world(SMALL);
  await off.lean(); await on.lean();
  const list = json(off.bytes(LIST)).value, index = json(on.bytes(INDEX)).value;
  // ids in the newest part, in the oldest, in several parts, and one that is not solved
  const families = new Map();
  list.forEach((r, i) => { const k = nearKey(r[0]), at = Math.floor((i - (index.parts[0].rows - PER)) / PER); families.set(k, (families.get(k) ?? new Set()).add(Math.max(0, at))); });
  const spread = [...families].filter(([, parts]) => parts.size >= 3).map(([k]) => k)[0];
  const ids = [list[0][0], list[list.length - 1][0], list[Math.floor(list.length / 2)][0], spread, "nobody-solved-this"], handle = list[3][1];
  assert.ok(spread, "a family with rows in three parts or more");
  for (const minutes of [1, 7]) { // (under five minutes: undated; past them: the last copy, dated)
    await off.later(minutes); await on.later(minutes);
    const want = await answers(await off.visitor(), ids, handle, minutes === 1);
    const got = await answers(await on.visitor(), ids, handle, minutes === 1);
    assert.deepEqual(got, want, `after ${minutes} min`);
    assert.ok(want[`near old ${ids[0]}`].rows.length > 0 && want.keptWhere.rows.length > 0 && want.version.solved === T);
    assert.equal(want[`near kept ${ids[0]}`].at, minutes === 1 ? null : T);
    assert.deepEqual(on.ctl.whole.filter((k) => k === LIST), [], "the one copy is never read");
    assert.deepEqual([built(on), built(off)], [[], []], "nothing is built");
    // the whole list, as one value
    const a = await wholes(await off.visitor(), minutes === 1), b = await wholes(await on.visitor(), minutes === 1);
    assert.deepEqual(b, a, `after ${minutes} min: the whole list`);
    assert.equal(JSON.parse(a.kept).length, list.length);
    assert.deepEqual([built(on), on.ctl.whole.filter((k) => k === LIST)], [[], []]);
  }
  // one problem, a fresh isolate in another data centre: the index (its first bytes, then its text) and the parts that have its rows
  for (const id of ids) {
    const lib = await on.visitor(), near = await lib.getSolvedNearKept(id);
    await settle();
    const named = P.partsNear(index, nearKey(id)), have = index.parts.map((p, i) => [i, json(on.bytes(PART + p.k)).value.some((r) => nearKey(r[0]) === nearKey(id))]).filter(([, h]) => h).map(([i]) => i);
    assert.deepEqual(named, have, `${id}: the parts named are those that have its rows`);
    assert.deepEqual(reads(on, PART).sort(), named.map((i) => `kv.get ${PART}${index.parts[i].k}`).sort(), `${id}: only those parts are read`);
    assert.deepEqual(on.ctl.whole.filter((k) => !k.startsWith(PART)), [INDEX], `${id}: and the index, once`);
    assert.equal(near.rows.length, list.filter((r) => nearKey(r[0]) === nearKey(id)).length);
    // again in the same isolate: nothing more is read
    on.ctl.trace.length = 0;
    await lib.getSolvedNearKept(id); await settle();
    assert.deepEqual(on.ctl.trace.filter((l) => l.startsWith("kv.get")), [], `${id}: a second time, from this isolate`);
  }
  assert.ok(P.partsNear(index, nearKey(spread)).length >= 3 && P.partsNear(index, "nobody-solved-this").length === 0);
  // the rows found in bytes (the tables, the slices, the live copy, the statistics from the list): the same rows, one after the other
  installWorld(on.w);
  const TM = await import(`../lib/tablesmake.ts?p=${++isolates}`);
  const fromParts = await TM.rowsOfParts(), fromOne = TM.rowsOf(new Uint8Array(off.bytes(LIST)));
  assert.deepEqual([fromParts.at, fromParts.length], [fromOne.at, fromOne.length]);
  assert.deepEqual([...fromParts.rows()], [...fromOne.rows()]);
  for (const i of [0, 1, PER - 1, PER, list.length - PER - 1, list.length - 1, index.parts[0].rows - 1, index.parts[0].rows]) assert.deepEqual(fromParts.row(i), fromOne.row(i), `row ${i}`);
  installWorld(off.w);
  assert.equal(await (await import(`../lib/tablesmake.ts?p=${++isolates}`)).rowsOfParts(), null, "without the switch: nothing, and nothing read");
});

test("past the length a copy may have, the parts are the only copy: the readers answer the same, nothing is built, and the next list follows the same rules", async () => {
  const off = await world(SMALL, { vars: LEAN }), on = await world(SMALL);
  await off.lean(); await on.lean();
  const list = json(off.bytes(LIST)).value, ids = [list[0][0], list[list.length - 1][0], "nobody-solved-this"], handle = list[3][1];
  on.w.kv.delete(LIST); // (as when its text is too long to be stored)
  for (const minutes of [1, 7]) {
    await off.later(minutes); await on.later(minutes);
    assert.deepEqual(await answers(await on.visitor(), ids, handle, minutes === 1), await answers(await off.visitor(), ids, handle, minutes === 1), `after ${minutes} min`);
    assert.deepEqual(built(on), [], "nothing is built");
    assert.deepEqual(await wholes(await on.visitor(), minutes === 1), await wholes(await off.visitor(), minutes === 1));
    assert.deepEqual(built(on), [], "nothing is built");
  }
  // the minute job knows the list by its index: its date, its rows
  installWorld(on.w);
  const lib = await on.visitor(false);
  assert.equal((await lib.mergesDue()).listAt, T);
  // a list with fewer rows than the parts have is not stored (the rows are counted by the index: no part is read for it)
  for (const k of LISTS) on.w.kv.delete(k);
  const keysBefore = partKeys(on).sort(), indexBefore = on.bytes(INDEX), more = json(indexBefore);
  more.value.rows += 5; more.value.parts[0].rows += 5; // (as if the stored list had five rows more than the one to be made)
  on.w.kv.set(INDEX, Buffer.from(JSON.stringify(more)));
  await on.later(10);
  assert.equal(await on.lean(), "kept");
  assert.deepEqual(on.said(), [["kept", "fewer_rows"]]);
  assert.deepEqual(reads(on, PART), []);
  assert.deepEqual(partKeys(on).sort(), keysBefore);
  // a list as new as the index is not stored over it
  on.w.kv.set(INDEX, indexBefore);
  await on.later(6);
  redate(on, INDEX, on.w.state.now);
  assert.equal(await on.lean(), "kept");
  assert.deepEqual(on.said(), [["kept", "newer_copy"]]);
  // the next one is: new parts beside the old ones, the index moved to them, dated by what was read
  on.w.kv.set(INDEX, indexBefore);
  await on.later(6);
  const began = on.w.state.now;
  assert.equal(await on.lean(), "made");
  const index = json(on.bytes(INDEX));
  assert.equal(index.at, began);
  assert.ok(index.value.parts.every((p) => p.k.startsWith(`${began}.`)));
  assert.ok(keysBefore.every((k) => on.w.kv.has(k)), "the parts of the list before are still there");
  // a copy stored by another writer while this one was reading its lists: looked at once more before the first part is written
  await on.later(11);
  const keys = partKeys(on).sort(), indexNow = on.bytes(INDEX);
  on.ctl.op = (l) => { if (l.startsWith("db solved_compact")) on.w.kv.set(LIST, Buffer.from(`{"at":${on.w.state.now},"value":[]}`)); return null; };
  assert.equal(await on.lean(), "kept");
  on.ctl.op = () => null;
  assert.deepEqual(on.said(), [["kept", "newer_copy"]]);
  assert.deepEqual([partKeys(on).sort(), on.bytes(INDEX)], [keys, indexNow], "nothing of it is stored");
});

test("a text too long to be stored is not made: the parts are stored and the step says so", async () => {
  const x = await world(SMALL);
  installWorld(x.w);
  const { leanSolved } = await import(`../lib/leansolved.ts?p=${++isolates}`);
  const deps = (more) => ({
    store: x.w.env.DESK_KV, answer: (fn) => x.w.fetchDb("", { body: JSON.stringify({ p_fn: fn, p_args: {} }) }), copyAt: async () => 0, copyKey: LIST,
    tried: { at: async () => 0, mark: async () => true }, ...more,
  });
  const plain = await leanSolved(deps({}), false);
  const stored = [];
  const parts = async (list, at) => { for (let i = 0; i < list.sizes.length; i++) stored.push({ at, ...list.sizes[i], text: Buffer.from(list.make(i).body).toString("utf8") }); return null; };
  const both = await leanSolved(deps({ parts, partRows: 500, oneMax: 20_000_000 }), false);
  assert.ok(Buffer.compare(Buffer.from(both.made.body).subarray(20), Buffer.from(plain.made.body).subarray(20)) === 0 && both.made.partsOnly === undefined, "short enough: the one text as before, after the parts");
  const n = stored.length;
  assert.equal(stored.map((p) => p.text.slice(p.text.indexOf("[") + 1, -2)).join(","), oneRows(Buffer.from(both.made.body)));
  const only = await leanSolved(deps({ parts, partRows: 500, oneMax: both.made.chars - 1 }), false);
  assert.deepEqual([only.made.partsOnly, only.made.body.length, only.made.chars], [true, 0, both.made.chars]);
  assert.equal(stored.length, 2 * n);
  assert.equal((await leanSolved(deps({ parts, partRows: 500, oneMax: both.made.chars }), false)).made.body.length, both.made.body.length, "exactly at the limit: still made");
  // parts that could not be stored: nothing is published, with the word given
  assert.deepEqual(await leanSolved(deps({ parts: async () => "parts_not_stored", oneMax: 1 }), false), { kept: "parts_not_stored" });
  // the stored rows are counted by the index when the step is told so
  assert.deepEqual(await leanSolved(deps({ partsRows: async () => 10_000_000 }), false), { kept: "fewer_rows" });
  assert.deepEqual(await leanSolved(deps({ partsRows: async () => null }), false), { kept: "stored_unread" });
  assert.ok("made" in await leanSolved(deps({ partsRows: async () => undefined }), false));
});

test("a reader never sees two lists mixed: a write that fails leaves the list before whole; a part of another date or a missing part is refused", async () => {
  const x = await world(SMALL);
  await x.lean();
  const first = json(x.bytes(INDEX)), list = json(x.bytes(LIST)).value, firstIndex = x.bytes(INDEX), firstOne = x.bytes(LIST);
  const ids = [list[0][0], list[list.length - 1][0]], handle = list[3][1];
  const before = await answers(await x.visitor(), ids, handle), wholeBefore = await wholes(await x.visitor());
  // one more proof in the database, so that the next list is another one
  const db = json(x.w.db.get("solved_compact?{}"));
  x.w.db.set("solved_compact?{}", Buffer.from(JSON.stringify([["a-new-problem", "alice", null, null, 0, "g:999999", 0, new Date(T).toISOString()], ...db])));
  for (const [name, fails] of [["the third part", (l) => l.startsWith(`kv.put ${PART}`) && l.endsWith(".2")], ["the index", (l) => l === `kv.put ${INDEX}`]]) {
    for (const k of LISTS) x.w.kv.delete(k);
    await x.later(11);
    x.ctl.op = (l) => { if (fails(l)) throw new Error("KV PUT failed"); return null; };
    assert.equal(await x.lean(), "kept", name);
    x.ctl.op = () => null;
    assert.deepEqual(x.said(), [["kept", "parts_not_stored"]], name);
    assert.ok(Buffer.compare(x.bytes(INDEX), firstIndex) === 0 && Buffer.compare(x.bytes(LIST), firstOne) === 0, `${name}: the index and the one copy are the list before`);
    assert.ok(!x.w.state.puts.includes(LIST) && !x.w.state.puts.includes(INDEX));
    assert.ok(partKeys(x).length > first.value.parts.length, `${name}: parts of the list that was not stored are there, and no reader is sent to them`);
    // (its date apart: the copy is now past its five minutes)
    const now = await answers(await x.visitor(), ids, handle, false);
    for (const k of Object.keys(now).filter((k) => k !== "version")) assert.deepEqual(now[k].rows, before[k].rows, `${name}: ${k}`);
    assert.equal(now.version.solved, T);
    assert.equal((await wholes(await x.visitor(), false)).kept, wholeBefore.kept, `${name}: the whole list`);
    assert.deepEqual(built(x), []);
    assert.ok(!JSON.stringify(now).includes("a-new-problem"));
  }
  // the next run stores it: every reader moves to the new list at once
  await x.later(11);
  for (const k of LISTS) x.w.kv.delete(k);
  assert.equal(await x.lean(), "made");
  const second = json(x.bytes(INDEX));
  assert.equal(second.value.rows, first.value.rows + 1);
  assert.equal(JSON.parse((await wholes(await x.visitor())).kept).length, first.value.rows + 1);
  // What the parts alone give when one of them is not the one the index names (no one copy to fall back to): nothing, never a list
  // with rows of two lists or with rows missing. The whole list is then built, as it is without any copy and without the switch.
  const lib = async () => { x.w.kv.delete(LIST); return x.visitor(); };
  installWorld(x.w);
  const TM = await import(`../lib/tablesmake.ts?p=${++isolates}`);
  const all = () => true, k1 = PART + second.value.parts[1].k, good = x.bytes(k1), id = json(good).value[0][0];
  const refused = async (name) => {
    assert.equal(await (await lib()).getSolvedKeptWhere(all), null, name);
    assert.equal(await (await lib()).getSolvedKeptWhere((x_) => x_ === id), null, name);
    const one = await lib(), near = await one.getSolvedNearKept(id), whole = await one.getSolvedWholeKept();
    await settle();
    assert.ok(built(x).length > 0 && near.at === null, `${name}: one problem's rows and the whole list are built, not taken from these parts`);
    assert.equal(whole.length, second.value.rows, name);
    x.w.kv.delete(LIST);
    assert.equal(await TM.rowsOfParts(), null, name);
  };
  assert.equal((await (await lib()).getSolvedKeptWhere(all)).length, second.value.rows);
  x.w.kv.set(k1, x.bytes(PART + first.value.parts[1].k));
  await refused("a part of the list before, under the key of the new one");
  x.w.kv.set(k1, Buffer.from(good.toString("utf8").replace(/\],\[.*$/, "]]}")));
  await refused("a part cut short that still reads as a list");
  x.w.kv.delete(k1);
  await refused("a missing part");
  x.w.kv.set(k1, good);
  assert.equal((await (await lib()).getSolvedKeptWhere(all)).length, second.value.rows);
  x.w.kv.delete(LIST);
  assert.equal((await TM.rowsOfParts()).length, second.value.rows);
  // an index that counts the parts' rows wrongly: the whole list is not made of them, as one value or as bytes
  const right = x.bytes(INDEX), wrong = json(right);
  wrong.value.parts[0].rows += 1; wrong.value.parts[1].rows -= 1;
  x.w.kv.set(INDEX, Buffer.from(JSON.stringify(wrong)));
  const one = await lib(), whole = await one.getSolvedWholeKept();
  await settle();
  assert.ok(built(x).length > 0 && whole.length === second.value.rows, "built, not taken from these parts");
  x.w.kv.delete(LIST);
  assert.equal(await TM.rowsOfParts(), null);
  x.w.kv.set(INDEX, right);
  assert.equal((await TM.rowsOfParts()).length, second.value.rows);
});

test("concurrent readers of the same parts index each apply their own age limit", async () => {
  const x = await world(SMALL);
  await x.lean();
  x.w.kv.delete(LIST);
  await x.later(40); // past the token page's 35 minutes, still usable on a dated problem page
  const only = await x.visitor();
  assert.equal(await only.getSolvedKept(() => true), null);
  assert.ok(!x.ctl.whole.includes(INDEX), "an expired index is not loaded or kept by a single reader");
  for (const datedFirst of [true, false]) {
    const lib = await x.visitor();
    const dated = () => lib.getSolvedWhere(() => true, true), tokens = () => lib.getSolvedKept(() => true);
    const results = await Promise.all(datedFirst ? [dated(), tokens()] : [tokens(), dated()]);
    const [page, usage] = datedFirst ? results : results.reverse();
    assert.equal(lib.rowsAt(page), T);
    assert.ok(page.length > 0);
    assert.equal(usage, null);
    await settle();
    assert.equal(x.ctl.whole.filter(k => k === INDEX).length, 1);
  }
});

test("an isolate that holds a newer list is not given older parts, and the date it gives is that list's", async () => {
  const x = await world(SMALL);
  await x.lean();
  const index = x.bytes(INDEX), id = json(x.bytes(LIST)).value[0][0];
  x.w.kv.delete(INDEX);
  redate(x, LIST, T + 60_000); // (a newer list stored as one copy, by a writer that stores no parts)
  await x.later(2);
  const lib = await x.visitor();
  assert.equal(lib.rowsAt(await lib.getSolvedWholeKept()), T + 60_000);
  x.w.kv.set(INDEX, index); // (the index of the list before becomes readable in this place only now: under five minutes old)
  x.w.state.now += 31_000;
  assert.equal(lib.rowsAt(await lib.getSolvedWholeKept()), T + 60_000);
  assert.equal(lib.rowsAt(await lib.getSolvedKeptWhere((i) => i === id)), T + 60_000);
  assert.equal(lib.rowsAt((await lib.getSolvedNearKept(id)).rows), T + 60_000);
  assert.equal((await lib.solvedVersion()).solved, T + 60_000);
  assert.deepEqual([reads(x, PART), built(x)], [[], []]);
});

test("two attempts whose lists have the same date never write the same key: a part left by the one that failed is never read for the other", async () => {
  // (103 rows a part: with this ledger, the two lists below then have a part of the same length with other rows, which a reader
  // who only looked at a part's date and length would take from its data centre's cache)
  const x = await world(SMALL, { vars: { ...ON, LIST_PART_ROWS: "103" } });
  assert.equal(await x.lean(), "made");
  await x.later(7);
  // the two lists' stored copies, a minute old: both attempts below read them, and both date their list from them
  const D = x.w.state.now - 60_000;
  for (const k of LISTS) x.w.kv.set(k, Buffer.concat([Buffer.from(`{"at":${D},"value":`), SMALL.db.get(k.slice(3)), Buffer.from("}")]));
  x.ctl.op = (l) => { if (l === `kv.put ${INDEX}`) throw new Error("KV PUT failed"); return null; };
  assert.equal(await x.lean(), "kept");
  x.ctl.op = () => null;
  assert.deepEqual(x.said(), [["kept", "parts_not_stored"]]);
  const keys1 = x.w.state.puts.filter((k) => k.startsWith(PART)), texts1 = keys1.map((k) => x.bytes(k).toString("utf8")), colo1 = new Map(x.w.colo);
  assert.ok(keys1.length > 20 && keys1.every((k) => k.startsWith(`${PART}${D}.`)));
  oneMoreProof(x);
  await x.later(5.5);
  assert.equal(await x.lean(), "made");
  assert.deepEqual(x.said(), [["made", "ok"]]);
  const index = json(x.bytes(INDEX)), keys2 = index.value.parts.map((p) => PART + p.k), texts2 = keys2.map((k) => x.bytes(k).toString("utf8"));
  assert.equal(index.at, D, "the same date as the attempt that failed");
  assert.equal(index.value.rows, texts1.reduce((n, t) => n + JSON.parse(t).value.length, 0) + 1, "one row more");
  assert.ok(texts2.some((t, i) => texts1[i] !== undefined && t !== texts1[i] && t.length === texts1[i].length), "the case is there: a part of the same length with other rows");
  assert.deepEqual(keys2.filter((k) => keys1.includes(k)), [], "no key of the attempt that failed");
  assert.ok(keys1.every((k) => x.w.kv.has(k)), "its parts are still stored, under their own keys");
  // a reader in the data centre where the first attempt ran: its cache still has that attempt's parts
  const want = json(x.bytes(LIST)).value.map((r) => r[0]);
  for (const far of [false, true]) {
    x.w.colo.clear();
    if (!far) for (const [k, v] of colo1) x.w.colo.set(k, v);
    const some = await (await x.visitor(false)).getSolvedKeptWhere(() => true);
    assert.deepEqual(some.map((r) => r.problem_id), want, "every row once, in the list's order");
    assert.ok(!x.ctl.whole.includes(LIST), "from the parts");
    if (!far) { x.w.colo.clear(); for (const [k, v] of colo1) x.w.colo.set(k, v); }
    assert.deepEqual((await (await x.visitor(false)).getSolvedWholeKept()).map((r) => r.problem_id), want);
    assert.ok(!x.ctl.whole.includes(LIST));
  }
});

test("an attempt that stalls while it stores its parts writes no index over a list stored meanwhile: a newer index, an index of the same date, or a newer one copy", async () => {
  // what: "index" = a later attempt of the lean step stores a newer list, parts and index (and its one copy, unless `only`: as when
  // the text is too long to be stored); "same" = the same, its list of the same date with one row more; "one" = the heavy step stores
  // a newer one copy and no parts.
  for (const [what, only] of [["index", false], ["index", true], ["same", false], ["same", true], ["one", false]]) {
    const x = await world(SMALL), say = `${what}${only ? ", parts only" : ""}`;
    assert.equal(await x.lean(), "made");
    if (only) x.w.kv.delete(LIST);
    await x.later(7);
    const D1 = x.w.state.now - 60_000, copies = (at) => { for (const k of LISTS) x.w.kv.set(k, Buffer.concat([Buffer.from(`{"at":${at},"value":`), SMALL.db.get(k.slice(3)), Buffer.from("}")])); };
    copies(D1);
    // the older attempt: the store answers its last part's write, and then it stalls (the index is the next thing it would write)
    const n = json(x.bytes(INDEX)).value.parts.length, put = x.w.env.DESK_KV.put;
    let seen = 0, reached, release;
    const atLast = new Promise((r) => { reached = r; }), go = new Promise((r) => { release = r; });
    x.w.env.DESK_KV.put = async (k, v, o) => { const r = await put(k, v, o); if (k.startsWith(PART) && ++seen === n) { reached(); await go; } return r; };
    const older = x.lean();
    await atLast;
    const mine = x.w.state.puts.filter((k) => k.startsWith(PART));
    assert.ok(mine.length === n && mine.every((k) => k.startsWith(`${PART}${D1}.`)) && !x.w.state.puts.includes(INDEX), `${say}: its parts are stored, its index is not`);
    // five and a half minutes later (the older attempt's mark has run out), in another isolate
    await x.later(5.5);
    let newest;
    if (what === "one") {
      newest = x.w.state.now - 60_000;
      x.w.kv.set(LIST, Buffer.concat([Buffer.from(`{"at":${newest}`), x.bytes(LIST).subarray(`{"at":${T}`.length)]));
    } else {
      oneMoreProof(x);
      if (what === "index") copies(x.w.state.now - 60_000);
      newest = what === "index" ? x.w.state.now - 60_000 : D1;
      assert.equal(await x.lean(), "made", say);
      if (only) x.w.kv.delete(LIST);
      assert.equal(json(x.bytes(INDEX)).at, newest);
    }
    const index = x.bytes(INDEX), one = x.bytes(LIST), puts = x.w.state.puts.length, rows = what === "one" ? json(one).value.length : json(index).value.rows;
    // the older attempt goes on
    release();
    assert.equal(await older, "kept", say);
    assert.deepEqual(x.said().at(-1), ["kept", "newer_copy"], say);
    assert.deepEqual(x.w.state.puts.slice(puts), [], `${say}: nothing is written after the stall`);
    assert.ok(x.bytes(INDEX) === index && x.bytes(LIST) === one, `${say}: the index and the one copy are the ones stored meanwhile`);
    assert.ok(mine.every((k) => x.w.kv.has(k)) && (what === "one" || !json(index).value.parts.some((p) => mine.includes(PART + p.k))), `${say}: its parts are left to run out, no index names them`);
    // a reader elsewhere: the newest list, whole
    x.w.env.DESK_KV.put = put;
    const lib = await x.visitor(), whole = await lib.getSolvedWholeKept();
    assert.deepEqual([whole.length, lib.rowsAt(whole)], [rows, newest], say);
    assert.equal(whole.some((r) => r.problem_id === "oeis-a999999"), what !== "one", say);
    assert.equal(x.ctl.whole.includes(LIST), what === "one", `${say}: from the ${what === "one" ? "one copy" : "parts"}`);
  }
});

test("an isolate keeps one form of the list: the parts it holds go when it has to read the one copy", async () => {
  const KEY = "ledger-merged-solved:c1";
  // a newer list stored as one copy only (as the merges store it), seen once the index is five minutes old
  const x = await world(SMALL);
  await x.lean();
  const id = json(x.bytes(LIST)).value[0][0], keep = (i) => i === id;
  await x.later(1);
  let lib = await x.visitor(), E = await import(`../lib/edgecache.ts?p=${isolates}`);
  assert.equal(lib.rowsAt(await lib.getSolvedKeptWhere(keep)), T);
  assert.ok(E.listPartsHeld(KEY) > 100_000 && E.heldAt(KEY) === 0, "the parts, and no one copy");
  redate(x, LIST, T + 120_000);
  x.w.state.now += 6 * 60_000;
  assert.equal(lib.rowsAt(await lib.getSolvedKeptWhere(keep)), T + 120_000);
  assert.deepEqual([E.listPartsHeld(KEY), E.heldAt(KEY)], [0, T + 120_000], "the one copy, and no part");
  // a part that cannot be read: the one copy of the same list is read in its place, the parts read before it are not kept beside
  // it, and the next reader takes its rows from that text without reading a part again
  const y = await world(SMALL);
  await y.lean();
  const index = json(y.bytes(INDEX)), all = () => true, rows = index.value.rows;
  await y.later(1);
  y.w.kv.delete(PART + index.value.parts.at(-1).k);
  lib = await y.visitor(); E = await import(`../lib/edgecache.ts?p=${isolates}`);
  assert.equal((await lib.getSolvedKeptWhere(all)).length, rows);
  assert.ok(reads(y, PART).length >= index.value.parts.length && y.ctl.whole.includes(LIST));
  assert.deepEqual([E.listPartsHeld(KEY), E.heldAt(KEY)], [0, T]);
  y.ctl.trace.length = 0;
  const again = await lib.getSolvedKeptWhere(keep);
  assert.deepEqual([again.length > 0, lib.rowsAt(again), reads(y, PART), E.listPartsHeld(KEY)], [true, T, [], 0]);
});

test("the date given for the list is never behind the list this isolate gives", async () => {
  // no index: the one copy is read. Its date is looked at every 30 seconds, by the reader of the rows and by the reader of the date,
  // each at its own moments: the date given counts the list this isolate holds.
  const x = await world(SMALL);
  await x.lean();
  x.w.kv.delete(INDEX);
  await x.later(7);
  const lib = await x.visitor();
  assert.equal(lib.rowsAt(await lib.getSolvedWholeKept()), T);
  x.w.state.now += 20_000;
  assert.equal((await lib.solvedVersion()).solved, T);
  redate(x, LIST, T + 300_000);
  x.w.state.now += 15_000;
  assert.equal(lib.rowsAt(await lib.getSolvedWholeKept()), T + 300_000);
  assert.equal((await lib.solvedVersion()).solved, T + 300_000);
});

test("the switch turned on, off, and on again: no reader is ever without a list, and an index left from before never hides a newer list", async () => {
  // a site that has only the one copy (made without the switch)
  const x = await world(SMALL, { vars: LEAN });
  assert.equal(await x.lean(), "made");
  const list = json(x.bytes(LIST)).value, ids = [list[0][0], list[list.length - 1][0]], handle = list[3][1];
  const want = await answers(await x.visitor(), ids, handle);
  // on: the readers find no parts and read the one copy, as before
  x.vars({ LIST_PARTS: "1", LIST_PART_ROWS: String(PER) });
  await x.later(1);
  const sameList = (a) => ({ ...a, version: { ...a.version, steps: 0 } }); // (the steps' list is a minute newer: not what is compared)
  assert.deepEqual(sameList(await answers(await x.visitor(), ids, handle)), sameList(want));
  assert.deepEqual(built(x), []);
  assert.ok(x.ctl.whole.includes(LIST) && !x.w.kv.has(INDEX));
  // the next lean step stores the parts (and the one copy beside them)
  for (const k of LISTS) x.w.kv.delete(k);
  await x.later(10);
  const second = x.w.state.now;
  assert.equal(await x.lean(), "made");
  assert.deepEqual([dateOf(x.bytes(INDEX)), dateOf(x.bytes(LIST))], [second, second]);
  await x.later(1);
  const onNow = await answers(await x.visitor(), ids, handle);
  assert.equal(onNow.version.solved, second);
  assert.deepEqual(x.ctl.whole.filter((k) => k === LIST), []);
  // off again: the one copy is there, with the same list; no key of the parts is touched
  x.vars({ LIST_PARTS: "0" });
  const offNow = await answers(await x.visitor(), ids, handle);
  assert.deepEqual(offNow, onNow);
  assert.deepEqual(x.ctl.trace.filter((l) => l.includes(":part")), []);
  // while it is off the lean step stores the one copy alone; the index stays behind, older
  for (const k of LISTS) x.w.kv.delete(k);
  const db = json(x.w.db.get("solved_compact?{}"));
  x.w.db.set("solved_compact?{}", Buffer.from(JSON.stringify([["a-new-problem", "alice", null, null, 0, "g:999999", 0, new Date(T).toISOString()], ...db])));
  await x.later(10);
  const third = x.w.state.now;
  assert.equal(await x.lean(), "made");
  assert.deepEqual([dateOf(x.bytes(INDEX)), dateOf(x.bytes(LIST))], [second, third]);
  assert.deepEqual(x.w.state.puts.filter(written), [MARK, LIST]);
  // on again: the index is older than the one copy, which is what every reader gets, and what the minute job counts from
  x.vars({ LIST_PARTS: "1" });
  await x.later(1);
  assert.equal((await (await x.visitor()).solvedVersion()).solved, third, "the date given by an isolate that holds no list yet");
  const lib = await x.visitor();
  const again = await answers(lib, ["a-new-problem", ...ids], handle);
  assert.equal(again.version.solved, third);
  assert.equal(again["near old a-new-problem"].rows.length, 1);
  assert.equal(JSON.parse((await wholes(await x.visitor())).kept).length, list.length + 1);
  assert.equal((await (await x.visitor()).mergesDue()).listAt, third);
  installWorld(x.w);
  assert.equal(await (await import(`../lib/tablesmake.ts?p=${++isolates}`)).rowsOfParts(), null, "the rows in bytes: from the one copy, which is newer");
  // and the lean step does not take the old index's row count or date for the list's
  await x.later(2);
  assert.equal(await x.lean(), "kept");
  assert.deepEqual(x.said(), [["kept", "lists_wait"]]);
});

test("off (\"0\", absent, any other word): a whole run of the minute job reads and writes the same keys, in the same order, with the same bytes, and touches no key of the parts", async () => {
  const runs = [];
  for (const vars of [LEAN, { ...LEAN, LIST_PARTS: "0" }, { ...LEAN, LIST_PARTS: "on", LIST_PART_ROWS: "300" }, { ...LEAN, LIST_PARTS: "1 " }]) {
    const x = await world(SMALL, { vars });
    const made = [];
    for (const minutes of [1, 1, 5, 6]) { await x.later(minutes); made.push(await x.run(), [...x.ctl.trace], [...x.w.state.puts]); }
    // a visitor's readers too
    const list = json(x.bytes(LIST)).value;
    const got = await answers(await x.visitor(), [list[0][0]], list[0][1], false);
    runs.push({ made, digest: x.w.digest(written), got, reads: [...x.ctl.trace], colo: [...x.w.colo.keys()].sort() });
    assert.deepEqual([...x.w.kv.keys(), ...x.w.colo.keys(), ...made.flat(2), ...x.ctl.trace].filter((k) => String(k).includes(":part")), []);
  }
  for (const r of runs.slice(1)) assert.deepEqual(r, runs[0]);
  assert.ok(runs[0].made.flat(2).includes(`kv.put ${LIST}`));
});

test("as shipped: the switch is \"1\" or \"0\", on only with the lean way that stores the parts, and the parts' size is the code's", () => {
  const config = readFileSync(new URL("../cloudflare.config.ts", import.meta.url), "utf8");
  const shipped = (name) => new RegExp(`^\\s*${name}: bindings\\.text\\("([^"]*)"\\),`, "m").exec(config)?.[1];
  assert.ok(["0", "1"].includes(shipped("LIST_PARTS")), "LIST_PARTS is given, as \"1\" or \"0\"");
  // (with LEAN_SOLVED off nothing stores the parts: the readers would look for an index at every read and never find one)
  if (shipped("LIST_PARTS") === "1") assert.equal(shipped("LEAN_SOLVED"), "1", "LIST_PARTS \"1\" needs LEAN_SOLVED \"1\"");
  assert.equal(shipped("LIST_PART_ROWS"), undefined, "LIST_PART_ROWS is for the tests: production cuts at lib/listparts.ts PART_ROWS");
});

test("a certificate never rebuilds an expired merged list or treats a missing copy as evidence of absence", async () => {
  const x = await world(SMALL);
  assert.equal(await x.lean(), "made");
  const list = json(x.bytes(LIST)), row = list.value[0], id = row[0];
  const visit = async (age) => { x.w.state.now = list.at + age; return x.visitor(); };
  const fresh = await visit(299999);
  assert.equal((await fresh.getCertificateRows(id))[0].problem_id, id);
  assert.deepEqual(await fresh.getCertificateRows("not-in-this-list"), []);
  assert.equal(reads(x, LIST).includes(`kv.get ${LIST}`), false);
  assert.deepEqual(built(x), []);

  x.w.kv.delete(LISTS[1]);
  const late = await visit(300000);
  const missing = await late.getCertificateRows(id);
  assert.deepEqual(built(x), []);
  assert.equal(missing, null);
  const { bucketOf, BUCKETS } = await import("../lib/profileslice.ts");
  x.w.kv.set(`pslice:v1:b${bucketOf("missingprofile")}`, Buffer.from(JSON.stringify({ n: BUCKETS, at: x.w.state.now, s: "1", h: {} })));
  const profile = await late.getCertificateProfile("MissingProfile");
  assert.equal(profile.ok, false);
  assert.equal(x.ctl.trace.filter((s) => s === "db profile").length, 1);
  const absent = await late.getCertificateProfile("MissingSlice");
  assert.equal(absent.ok, false);
  assert.equal(x.ctl.trace.filter((s) => s === "db profile").length, 2);
  assert.deepEqual(built(x), []);

  // A positive exact database row is decisive, even when its family has other rows. A miss is not.
  const source = ["target", "Author", null, null, 0, "g:7", 1, "2026-12-01T10:00:00Z"];
  const read = async (value, age = 299999) => {
    const db = await visit(300000);
    x.w.kv.set(LISTS[1], Buffer.from(JSON.stringify({ at: x.w.state.now - age, value })));
    const got = await db.getCertificateRows("target");
    assert.deepEqual(built(x), []);
    return got;
  };
  const child = ["target.R1.H1", ...source.slice(1)];
  assert.deepEqual((await read([child, source])).map((s) => s.handle), ["Author"]);
  for (const bad of [[], [child], [source, source], [source.slice(0, 7)]]) assert.equal(await read(bad), null);
  assert.equal(await read([source], 300000), null);
  assert.equal(await read([source], -1000), null);
  x.w.kv.delete(LISTS[1]);
  const cold = await x.visitor();
  x.w.kv.delete(LISTS[0]);
  assert.equal(await cold.getStepTree("target", false, true), null);
  assert.equal(x.ctl.trace.includes("db steps_compact"), false);
});

test("a fresh profile cache cannot rule out a later proof from a newer solved list", async () => {
  const x = await world(SMALL);
  assert.equal(await x.lean(), "made");
  const { bucketOf, BUCKETS } = await import("../lib/profileslice.ts");
  const at = dateOf(x.bytes(INDEX)), handle = "NewProof";
  const setSlice = (date) => x.w.kv.set(`pslice:v1:b${bucketOf(handle.toLowerCase())}`,
    Buffer.from(JSON.stringify({ n: BUCKETS, at: date, s: "1", h: {} })));
  const profile = { handle, solutions: [], events: [], live: [], firstSeen: null, claims: 0 };
  x.w.db.set("profile?" + JSON.stringify({ handle }), Buffer.from(JSON.stringify(profile)));
  const visit = await x.visitor();
  setSlice(at - 180_000);
  assert.equal((await visit.getProfileRead(handle)).ok, true);
  await settle();
  assert.equal((await visit.getCertificateProfile(handle)).ok, false, "profile cache hides the age of its input");
  // The reader can have a newer index than a subsequent KV read.
  const id = json(SMALL.db.get("solved_compact?{}"))[0][0];
  assert.ok((await visit.getCertificateRows(id)).some((s) => s.problem_id === id));
  const saved = [INDEX, LIST].filter((k) => x.bytes(k)).map((k) => [k, x.bytes(k)]);
  for (const [k] of saved) redate(x, k, at - 180_000);
  x.w.state.now += 31_000;
  assert.equal((await visit.getCertificateProfile(handle)).ok, false, "the newer index already read still counts");
  for (const [k, v] of saved) x.w.kv.set(k, v);
  setSlice(at);
  x.w.state.now += 60_000; // past the per-handle slice memo and the KV read cache
  assert.equal((await visit.getCertificateProfile(handle)).ok, true, "same generation, complete negative");
  x.w.state.now = at + 300_000;
  assert.equal((await visit.getCertificateProfile(handle)).ok, false, "exactly five minutes");
  assert.deepEqual(built(x), []);
});

test("a background refresh cannot date a certificate's stale negative profile", async () => {
  const x = await world(SMALL);
  assert.equal(await x.lean(), "made");
  const { bucketOf, BUCKETS } = await import("../lib/profileslice.ts");
  const at = dateOf(x.bytes(INDEX)), handle = "NewProof";
  const set = (solutions) => x.w.db.set("profile?" + JSON.stringify({ handle }),
    Buffer.from(JSON.stringify({ handle, solutions, events: [], live: [], firstSeen: null, claims: 0 })));
  x.w.state.now = at - 300_000;
  set([]);
  await (await x.visitor()).getProfileCopy(handle);
  await settle();
  x.w.state.now = at;
  x.w.kv.set(`pslice:v1:b${bucketOf(handle.toLowerCase())}`,
    Buffer.from(JSON.stringify({ n: BUCKETS, at, s: "1", h: {} })));
  set([{ problem_id: "target", pr_url: "https://github.com/example/demo/pull/42", points: 0, created_at: new Date(at).toISOString() }]);
  const visit = await x.visitor(false);
  const old = await visit.getCertificateProfile(handle);
  assert.deepEqual(old.value.solutions, []);
  assert.equal(old.ok, false, "the newer date belongs to the refreshed object");
  await settle();
  assert.equal((await visit.getCertificateProfile(handle)).value.solutions[0].problem_id, "target");
});

test("an older whole cannot disprove a certificate when a newer part is missing", async () => {
  const x = await world(SMALL);
  assert.equal(await x.lean(), "made");
  const { at, value } = json(x.bytes(LIST)), id = value[0][0];
  const visit = await x.visitor();
  for (const k of partKeys(x)) x.w.kv.delete(k);
  x.w.kv.delete(LISTS[1]);
  x.w.kv.set(LIST, Buffer.from(JSON.stringify({ at: at - 180_000, value: value.slice(1) })));
  assert.equal(await visit.getCertificateRows(id), null);
  assert.deepEqual(built(x), []);
});

test("a late list: fresh shares say who is credited, the last list only gives that same pull request's date and sense", async () => {
  const x = await world(SMALL);
  assert.equal(await x.lean(), "made");
  const list = json(x.bytes(LIST)), { expandSolvedSnapshot } = await import("../lib/solvedrows.ts");
  const mine = expandSolvedSnapshot(json(x.bytes(LIST)).value).find((s) => s.handle && !(s.contributors ?? []).length && /pull/.test(s.pr_url ?? "") && list.value.filter((r) => r[0] === s.problem_id).length === 1);
  const id = mine.problem_id, key = "contributions?" + JSON.stringify({ problem: id });
  const share = (handle, pr, role = "proof", item = id) => ({ handle, share: 1, roles: [{ role, item, pr }] });
  x.w.kv.delete(LISTS[1]);
  const ask = async (shares, age = 20 * 60_000, wait = 0) => {
    x.w.state.now = list.at + age;
    x.w.kv.delete("v1:" + key);
    x.w.db.set(key, Buffer.from(JSON.stringify(shares)));
    const db = await x.visitor();
    assert.equal(await db.getCertificateRows(id), null, "the list is late");
    const read = await db.getContributionsOrNull(id);
    x.w.state.now += wait;
    const got = await db.getCertificateRowFromShares(id, read);
    assert.deepEqual(built(x), [], "nothing is rebuilt");
    return got;
  };
  const good = await ask([share(mine.handle.toUpperCase(), mine.pr_url)]);
  assert.deepEqual(good.map((s) => [s.problem_id, s.handle, s.pr_url, s.created_at, s.polarity]), [[id, mine.handle, mine.pr_url, mine.created_at, mine.polarity]]);
  // Another person, another pull request, two proofs, another problem, a step, no share: cannot tell.
  for (const bad of [[share("someone-else", mine.pr_url)], [share(mine.handle, mine.pr_url + "9")], [share(mine.handle, mine.pr_url), share("b", mine.pr_url)],
    [share(mine.handle, mine.pr_url, "proof", "other")], [share(mine.handle, mine.pr_url, "step")], []]) assert.equal(await ask(bad), null);
  assert.equal(await ask([share(mine.handle, mine.pr_url)], 20 * 60_000, 300_000), null, "shares five minutes old are not fresh");
  const db = await x.visitor();
  assert.equal(await db.getCertificateRowFromShares(id, null), null, "the database did not answer");
  assert.equal(await db.getCertificateRowFromShares(id, [share(mine.handle, mine.pr_url)]), null, "shares that this isolate did not read have no date");
});

test("a late list: the shares are dated by what was read, not by a refresh that ended meanwhile", async () => {
  const x = await world(SMALL);
  assert.equal(await x.lean(), "made");
  const list = json(x.bytes(LIST)), { expandSolvedSnapshot } = await import("../lib/solvedrows.ts");
  const mine = expandSolvedSnapshot(json(x.bytes(LIST)).value).find((s) => !(s.contributors ?? []).length && /pull/.test(s.pr_url));
  const id = mine.problem_id, key = "contributions?" + JSON.stringify({ problem: id });
  const set = (handle, pr) => x.w.db.set(key, Buffer.from(JSON.stringify([{ handle, share: 1, roles: [{ role: "proof", item: id, pr }] }])));
  x.w.kv.delete(LISTS[1]);
  for (const [age, signed] of [[60_000, true], [355_000, false]]) {
    x.w.state.now = list.at + 20 * 60_000;
    set(mine.handle, mine.pr_url);
    x.w.colo.clear();
    await (await x.visitor()).getContributionsOrNull(id);
    await settle();
    x.w.state.now += age;
    set("someone-else", mine.pr_url + "9"); // credited anew since
    const db = await x.visitor(false), read = await db.getContributionsOrNull(id);
    assert.equal(read[0].handle, mine.handle, "the copy is served");
    await settle(); // the refresh behind it ends before the list is looked at
    assert.equal(!!(await db.getCertificateRowFromShares(id, read)), signed, `${age / 1000} s`);
  }
});
