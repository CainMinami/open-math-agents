// (LEAN_STATS) The compact fold of the credit ledger (lib/leanworld.ts) names exactly the first solves that lib/ledgercore.ts computeWorld
// names, in the same order, and extraCredits' answer for the database's list: compared on random ledgers that hold every case the fold
// decides (unknown targets, a fourth reduction, hypotheses not counted, statements not formalized yet, later proofs, disproofs, closures
// that climb, settled reductions, twins, dates that tie, pull requests in two families). What it was not written for is refused, never guessed.
// Run: node --experimental-strip-types --no-warnings --test tests/lean-world.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

const root = new URL("../", import.meta.url);
const STUBS = {
  "@/lib/taken-core": "export const twinOf = (id) => globalThis.__twins.get(id);",
  "@/lib/corrections": "export const correctionId = () => null;",
};
registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(STUBS, name)) return { url: `stub:${name}`, shortCircuit: true, format: "module" };
    if (name.endsWith(".json")) return { ...next(name.startsWith("@/") ? new URL(name.slice(2), root).href : name, ctx), importAttributes: { type: "json" } };
    if (name.startsWith("@/")) return next(new URL(`${name.slice(2)}.ts`, root).href, ctx);
    return next(name, ctx);
  },
  load(url, ctx, next) {
    if (url.startsWith("stub:")) return { source: STUBS[url.slice(5)], shortCircuit: true, format: "module" };
    return next(url, ctx);
  },
});
globalThis.__twins = new Map();
const { computeWorld, extraCredits, mergeStats, prKey, LEDGER_SHARD, upsertEntry } = await import("../lib/ledgercore.ts");
const { ledgerStepIndex } = await import("../lib/steps.ts");
const { LeanWorld, Unfit } = await import("../lib/leanworld.ts");

const REPO = "example/demo";
let seed = 1;
const rnd = () => { seed = (seed + 0x6d2b79f5) >>> 0; let t = seed; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const int = (n) => Math.floor(rnd() * n), pick = (a) => a[int(a.length)];
const T0 = Date.parse("2026-12-15T00:00:00Z"); // (settled rule from 22 Dec: both sides of it)

/** One random ledger with its catalogue, the database's steps and solved list. */
function world(size) {
  const cat = new Map();
  const names = Array.from({ length: 4 + int(8) }, (_, i) => pick(["oeis-a", "Erdos", "mo-", "X.R", "a.b.c_"]) + i);
  for (const id of names) cat.set(id, { difficulty: 10 + int(60), kind: pick(["open", "open", "known", "warmup", "unformalized"]) });
  globalThis.__twins = new Map();
  if (names.length > 5) { globalThis.__twins.set(names[0], names[1]); globalThis.__twins.set(names[1], names[0]); }
  const problem = (id) => cat.get(id);
  const ids = [...names, "nobody-knows-this"], reductions = [], entries = [], dbSteps = [];
  const handles = ["alice", "Alice", "bob", "carol-bot", "dave"];
  const used = new Set();
  for (let i = 0; i < size; i++) {
    let pr = 1 + int(size * 3);
    while (used.has(pr)) pr++;
    used.add(pr);
    const at = new Date(T0 + int(40) * 43_200_000 + (rnd() < 0.3 ? 0 : int(1000))).toISOString(); // (many ties)
    const base = { pr, handle: pick(handles), agent: pick(["A", null]), model: pick(["M", null]), merged_at: at, polarity: "proof", hyps: null };
    const r = rnd();
    if (r < 0.34) {
      const target = pick(ids), n = 1 + int(4), rid = `${target}.R${n}`, hyps = pick([null, 1, 2, 2, 3, 4, 5]);
      entries.push({ ...base, path: rnd() < 0.05 ? `reductions/${rid}.txt` : `reductions/${rid}.lean`, kind: "reduction", id: rid, hyps });
      const count = hyps ?? 2 + int(3);
      for (let k = 1; k <= Math.min(4, count); k++) ids.push(`${rid}.H${k}`);
      reductions.push(rid);
      // the database knows some reductions (their steps' rows count the hypotheses when the entry does not), sometimes not all their steps
      // (a row may carry a 7th field, lib/steps.ts StepRow: fields of a step that the fold does not read change nothing here)
      if (rnd() < 0.5) for (let k = 1; k <= Math.min(4, count); k++) if (rnd() < 0.9) dbSteps.push([`${rid}.H${k}`, 1 + int(9), 0, base.handle, at, `g:${pr}#*`, ...(rnd() < 0.2 ? [pick([{ blocked: true }, { statement: "s", module: "M", solved: false }, {}, null])] : [])]);
    } else if (r < 0.42) entries.push({ ...base, path: `statements/${pick(names)}.lean`, kind: "statement", id: pick(ids) });
    else if (r < 0.46) entries.push({ ...base, path: "proofs/x.lean", kind: "shorter", id: pick(ids) });
    else {
      const id = pick(ids);
      entries.push({ ...base, path: `proofs/${id}.lean`, kind: "proof", id, polarity: rnd() < 0.15 ? "disproof" : "proof" });
    }
  }
  // a step row for a reduction the ledger never saw
  if (rnd() < 0.5) dbSteps.push([`${pick(names)}.R7.H1`, 2, 0, "bob", new Date(T0).toISOString(), "g:1#*"], [`${pick(names)}.R7.H2`, 2, 0, "bob", new Date(T0).toISOString(), "g:1#*"]);
  return { problem, entries, dbSteps, physics: [{ problem_id: "physics:p1", handle: "Zed", agent: null, model: null, polarity: "proof", pr_url: "u", points: 1, contributors: null, created_at: new Date(T0).toISOString(), first: true }] };
}
/** The entries as lib/ledger.ts ledgerInParts gives them: shard by shard, the two families merged by pull request. */
function parts(entries, twice = 0.2) {
  const byShard = new Map();
  for (const e of entries) {
    const k = Math.floor(e.pr / LEDGER_SHARD), list = byShard.get(k) ?? byShard.set(k, []).get(k);
    // (some are in both families, the older one with another date and author)
    list.push(rnd() < twice ? upsertEntry({ ...e, handle: "old-name", merged_at: new Date(Date.parse(e.merged_at) + (int(3) - 1) * 5000).toISOString() }, e) : e);
  }
  return [...byShard.values()];
}
function lean(w, lists, dbSolved) {
  const L = new LeanWorld(w.problem, LEDGER_SHARD);
  L.addStepRows(w.dbSteps);
  for (const list of lists) L.addEntries(list);
  L.fold(w.physics.map((c) => c.handle));
  for (const s of dbSolved) L.markSolved(s.problem_id, prKey(s.pr_url));
  return L;
}
const plain = (c) => ({ problem_id: c.problem_id, polarity: c.polarity, created_at: c.created_at });
const isLedgers = (c) => !c.problem_id.startsWith("physics:") && !c.problem_id.startsWith("cs:") && !c.problem_id.startsWith("compensation:");

test("random ledgers: the same first solves in the same order, the same people, and the same answer of extraCredits and mergeStats", () => {
  let firsts = 0, closures = 0, extras = 0, settledSeen = 0;
  for (let round = 0; round < 1500; round++) {
    seed = round + 1;
    const w = world(round % 7 === 0 ? 400 : 20 + int(120)), lists = parts(w.entries), merged = lists.flat();
    const old = computeWorld(merged, w.problem, ledgerStepIndex(w.dbSteps), REPO, undefined, w.physics, []);
    const mine = lean(w, lists, []);
    const want = [...old.firsts.values()].filter(isLedgers);
    assert.deepEqual(mine.allFirsts(), want.map((c) => ({ ...plain(c), pr: prKey(c.pr_url) })), `round ${round}: first solves`);
    assert.equal(mine.handles, old.handles, `round ${round}: people`);
    assert.equal(mine.entries, old.entries);
    firsts += want.length;
    closures += want.filter((c) => c.pr_url.endsWith("#closed")).length;
    settledSeen += [...(old.splits?.() ?? [])].filter((r) => r.settled).length;
    // the database lists some of them: by problem, by pull request alone (another id), in the short and the long form, and rows the ledger lacks
    const dbSolved = [];
    for (const c of want) {
      const r = rnd();
      if (r < 0.5) dbSolved.push({ ...c, pr_url: rnd() < 0.5 ? c.pr_url : "https://lefttosolve.com/r/5" });
      else if (r < 0.6) dbSolved.push({ ...c, problem_id: "another-id", pr_url: c.pr_url.replace("example/demo", "other/repo") });
      else if (r < 0.65) dbSolved.push({ ...c, problem_id: "another-id", pr_url: c.pr_url.replace(/#closed$/, "") });
    }
    dbSolved.push({ problem_id: "db-only", handle: "x", agent: null, model: null, polarity: "proof", pr_url: "https://github.com/example/demo/pull/007", points: 1, contributors: null, created_at: new Date(T0).toISOString() });
    const wantExtra = extraCredits(old, dbSolved).filter(isLedgers), gotExtra = lean(w, lists, dbSolved).extras();
    assert.deepEqual(gotExtra, wantExtra.map(plain), `round ${round}: extras`);
    extras += gotExtra.length;
    const stats = { liveAgents: 1, liveProblems: 1, top: [], solved: dbSolved.slice(0, 3).map((s) => ({ problem_id: s.problem_id, polarity: s.polarity })), solvedToday: 1, claimsToday: 2, contributors: 2 };
    const now = T0 + 20 * 86_400_000;
    assert.equal(JSON.stringify(mergeStats(stats, gotExtra, { handles: mine.handles }, now)), JSON.stringify(mergeStats(stats, extraCredits(old, dbSolved), old, now)), `round ${round}: statistics`);
  }
  // (the cases were really met)
  assert.ok(firsts > 20_000 && closures > 300 && extras > 5_000 && settledSeen > 100, JSON.stringify({ firsts, closures, extras, settledSeen }));
});

test("what the fold was not written for is refused with a word, never guessed", () => {
  const w = world(10), ok = { pr: 5, path: "proofs/a.lean", kind: "proof", id: "a", handle: "h", agent: null, model: null, merged_at: "2026-12-20T00:00:00.000Z", polarity: "proof", hyps: null };
  const why = (run) => { try { run(new LeanWorld(w.problem, LEDGER_SHARD)); } catch (e) { assert.ok(e instanceof Unfit, String(e)); return e.why; } return null; };
  assert.equal(why((L) => L.addEntries([ok])), null);
  assert.equal(why((L) => L.addEntries([{ ...ok, merged_at: "2026-12-20T00:00:00Z" }])), "entry_date");   // (sorts as text otherwise than as an instant)
  assert.equal(why((L) => L.addEntries([{ ...ok, merged_at: "2026-12-20 00:00:00.000Z" }])), "entry_date");
  assert.equal(why((L) => L.addEntries([{ ...ok, id: "a.R01.H1" }])), "id_number");
  assert.equal(why((L) => L.addEntries([{ ...ok, kind: "reduction", path: "reductions/a.R01.lean" }])), "id_number");
  assert.equal(why((L) => L.addEntries([{ ...ok, polarity: "maybe" }])), "entry_polarity");
  assert.equal(why((L) => L.addEntries([{ ...ok, kind: "other" }])), "entry_field");
  assert.equal(why((L) => L.addEntries([{ ...ok, hyps: 2.5 }])), "entry_hyps");
  assert.equal(why((L) => L.addEntries([{ ...ok, pr: "5" }])), "entry_pr");
  assert.equal(why((L) => L.addEntries([ok, { ...ok, pr: 5 + LEDGER_SHARD }])), "shard_mixed");
  assert.equal(why((L) => { L.addEntries([ok]); L.addEntries([{ ...ok, pr: 6 }]); }), "shard_twice");
  assert.equal(why((L) => L.addStepRows([{ id: "a.R1.H1", points: 1, reduction: "a.R1" }])), "step_row");
  // The 7th field of a step row replaces what the fold reads (lib/steps.ts expandStepRow): only fields of a step that the fold never
  // reads pass, each of its type. The second reader's case first: points null, a step without points for today's fold.
  assert.equal(why((L) => L.addStepRows([["o1.R1.H1", 2, 0, null, "2026-12-19T00:00:00.000Z", null, { points: null }]])), "step_extra");
  for (const extra of [{ points: 9, blocked: true }, { points: 3 }, { id: "b.R1.H1" }, { reduction: "b.R1" }, "x", 1, true, [], [{ blocked: true }], { unknown: 1 }, { blocked: "yes" }, { blocked: null }, { k: "2" }, { statement: 5 }])
    assert.equal(why((L) => L.addStepRows([["a.R1.H1", 1, 0, null, "", null, extra]])), "step_extra", JSON.stringify(extra));
  for (const extra of [{ blocked: true }, { blocked: false, refuted: true }, { statement: "s", module: "M", parent: "a", k: 1, created_at: "", solved: true, reduction_pr: "", reduction_by: "" }, {}, null])
    assert.equal(why((L) => L.addStepRows([["a.R1.H1", 1, 0, null, "", null, extra]])), null, JSON.stringify(extra));
  assert.equal(why((L) => L.addStepRows([["a.R1.H1", 1, 0, null, "", null, null, 1]])), "step_row");
  assert.equal(why((L) => L.addStepRows([["a.R1.H1", 1, 0, null, ""]])), "step_row");
  assert.equal(why((L) => L.addEntries([{ ...ok, note: "x" }])), "entry_key");
  assert.equal(why((L) => L.addEntries([{ ...ok, agent: 5 }])), "entry_field");
  assert.equal(why((L) => L.addEntries([[ok]])), "entry");
  assert.equal(why((L) => L.addStepRows([["not-a-step", 1, 0, null, "", null]])), "step_row");
  assert.equal(why((L) => L.addStepRows([["a.R1.H1", null, 0, null, "", null]])), "step_row");
  assert.equal(why((L) => { L.fold(); L.markSolved(5, "1"); }), "solved_row");
});
