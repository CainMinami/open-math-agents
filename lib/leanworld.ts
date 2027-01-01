/**
 * (LEAN_STATS) Which problems and steps have a first solve in the credit ledger, decided exactly as lib/ledgercore.ts
 * computeWorld decides it, on compact state: numbers in typed arrays instead of one object and several strings per entry, step
 * and reduction. computeWorld on the whole ledger, with the lists it needs beside it, is what the minute job could not hold in
 * 128 MB (31 Dec 2026: most runs ended exceededMemory and the desk's solved list was renewed every few hours).
 *
 * Only what the STATISTICS need is kept: the first solves (id, polarity, date, pull request) and the number of people. No
 * points, no events, no credits per person: the boards, the solved list and the profiles still come from computeWorld.
 * tests/lean-world.test.mjs compares the two on random ledgers, entry for entry.
 *
 * Anything this fold was not written for (an id with a number written "R01", a date in another form than toISOString's, a
 * row of another shape...) throws Unfit: the caller then makes the statistics as before, from computeWorld. It never guesses.
 */
import { REDUCTION_FILE_RE, STEP_RE } from "@/lib/steps";
import { SETTLED_ZERO_FROM, settledBefore } from "@/lib/settled";
import type { Lookup } from "@/lib/ledgercore";

/** An input the lean fold does not handle; `why` is a short fixed word for the log (never data). */
export class Unfit extends Error {
  readonly why: string;
  constructor(why: string) { super(`lean fold: ${why}`); this.why = why; this.name = "Unfit"; }
}

const KIND: Record<string, number> = { proof: 0, reduction: 1, statement: 2, shorter: 3 };
const canonical = (digits: string) => digits.length === 1 || digits.charCodeAt(0) !== 48;

/** A list of numbers that grows (typed: 1, 4 or 8 bytes a value). */
class Column<T extends Int32Array | Uint8Array | Float64Array | Int8Array> {
  n = 0;
  a: T;
  private readonly fill: number;
  constructor(a: T, fill = 0) { this.a = a; this.fill = fill; if (fill) a.fill(fill); }
  private room(i: number) {
    if (i < this.a.length) return;
    const next = new (this.a.constructor as { new(n: number): T })(Math.max(i + 1, this.a.length * 2));
    if (this.fill) next.fill(this.fill);
    next.set(this.a as unknown as ArrayLike<number> & T);
    this.a = next;
  }
  set(i: number, v: number) { this.room(i); this.a[i] = v; if (i >= this.n) this.n = i + 1; }
  get(i: number): number { return i < this.a.length ? this.a[i] : this.fill; }
}
const ints = (fill = 0) => new Column(new Int32Array(4096), fill);
const bytes = () => new Column(new Uint8Array(4096));

export type LeanFirst = { problem_id: string; polarity: string; created_at: string };

/** What the 7th field of a step row may hold here: fields of lib/db.ts Step that today's fold does not read, with their types. */
const STEP_EXTRA: Record<string, string> = { parent: "string", k: "number", statement: "string", module: "string", created_at: "string", solved: "boolean", refuted: "boolean", blocked: "boolean", reduction_pr: "string", reduction_by: "string" };
const ENTRY_KEYS = new Set(["pr", "path", "kind", "id", "handle", "agent", "model", "merged_at", "polarity", "hyps"]);
export class LeanWorld {
  // Ids. A node is a catalogue id (or any id that is not of a step's form), or the step <reduction>.H<k>; a reduction is
  // <target node>.R<n>. An id is its text exactly when its numbers are written without a leading zero, which is checked.
  private readonly roots = new Map<string, number>();
  private readonly rootName: string[] = [];
  private nodes = 0;
  private readonly nRoot = ints(-1);    // node -> index in rootName, or -1 for a step
  private readonly nRed = ints(-1);     // step node -> its reduction
  private readonly nK = bytes();        // step node -> k
  private readonly redAt = new Map<number, number>(); // target node * 100 + n -> reduction
  private reds = 0;
  private readonly rTarget = ints(-1);
  private readonly rNum = bytes();
  private readonly rStep = ints(-1);    // reduction * 4 + k - 1 -> step node
  // The database's steps (lib/steps.ts ledgerStepIndex): which ids it registered.
  private readonly dbStep = bytes();
  dbSteps = 0;
  // The ledger's entries.
  private readonly ePr = ints();
  private readonly eKind = bytes();
  private readonly eNode = ints(-1);    // proof, statement, shorter: the id; reduction: its target (-1: a path of another form)
  private readonly eNum = bytes();      // reduction: its number
  private readonly eHyps = new Column(new Int8Array(4096));
  private readonly ePol = bytes();      // 1: disproof
  private readonly eMs = new Column(new Float64Array(4096));
  private readonly eWho = ints();
  entries = 0;
  private readonly who = new Map<string, number>();
  private readonly shards = new Set<number>();
  // The fold.
  private readonly first = ints(-1);    // node -> index of its first solve
  private readonly fNode = ints();
  private readonly fPol = bytes();
  private readonly fMs = new Column(new Float64Array(4096));
  private readonly fPr = ints();
  private readonly fClosed = bytes();
  firsts = 0;
  handles = 0;
  private folded = false;
  // The database's solutions (lib/ledgercore.ts extraCredits): the problems it lists, and the pull requests.
  private readonly dbSolved = bytes();
  private dbPr: Uint8Array = new Uint8Array(0);
  dbRows = 0;

  private readonly problem: Lookup;
  private readonly shardSize: number;
  private readonly settledFrom: number;
  constructor(problem: Lookup, shardSize: number, settledFrom = SETTLED_ZERO_FROM) { this.problem = problem; this.shardSize = shardSize; this.settledFrom = settledFrom; }

  private root(name: string, create: boolean): number {
    const got = this.roots.get(name);
    if (got !== undefined || !create) return got ?? -1;
    const node = this.nodes++;
    this.roots.set(name, node);
    this.nRoot.set(node, this.rootName.push(name) - 1);
    return node;
  }
  private red(target: number, n: number, create: boolean): number {
    const key = target * 100 + n, got = this.redAt.get(key);
    if (got !== undefined || !create) return got ?? -1;
    const r = this.reds++;
    this.redAt.set(key, r);
    this.rTarget.set(r, target);
    this.rNum.set(r, n);
    return r;
  }
  private step(r: number, k: number, create: boolean): number {
    const got = this.rStep.get(r * 4 + k - 1);
    if (got >= 0 || !create) return got;
    const node = this.nodes++;
    this.rStep.set(r * 4 + k - 1, node);
    this.nRed.set(node, r);
    this.nK.set(node, k);
    return node;
  }
  /** The node of an id (-1 when there is none and `create` is false). */
  private nodeOf(id: string, create: boolean): number {
    if (typeof id !== "string") throw new Unfit("id_type");
    const path: number[] = [];
    let s = id;
    for (let m = STEP_RE.exec(s); m; m = STEP_RE.exec(s)) {
      if (!canonical(m[2])) { if (create) throw new Unfit("id_number"); return -1; }
      path.push(Number(m[2]), Number(m[3]));
      s = m[1];
    }
    let node = this.root(s, create);
    for (let i = path.length - 2; i >= 0 && node >= 0; i -= 2) {
      const r = this.red(node, path[i], create);
      node = r < 0 ? -1 : this.step(r, path[i + 1], create);
    }
    return node;
  }
  /** The id of a node, as text. */
  private idOf(node: number): string {
    const r = this.nRed.get(node);
    return r < 0 ? this.rootName[this.nRoot.get(node)] : `${this.idOf(this.rTarget.get(r))}.R${this.rNum.get(r)}.H${this.nK.get(node)}`;
  }

  /** Rows of the database's compact list of steps: [id, points, ...] (lib/steps.ts StepRow). */
  addStepRows(rows: unknown[]): void {
    if (this.folded) throw new Error("lean fold: steps after the fold");
    for (const row of rows) {
      // lib/steps.ts StepRow, [id, points, solved, reduction_by, created_at, pr, extra?]. Today's fold (lib/ledgercore.ts computeWorld,
      // through lib/steps.ts ledgerStepIndex and stepFacts) reads a step's id, points and reduction: fields 0 and 1, unless the 7th
      // field is there, whose keys then replace them (expandStepRow spreads it). Modelled here: a row of 6 or 7 fields whose id is a
      // step's and whose points are a number, with no 7th field, or one that holds only the keys of STEP_EXTRA, each of its type
      // (fields of lib/db.ts Step that the fold never reads). Anything else (another key, id, points or reduction among them, another
      // type, another length) is left to today's path.
      if (!Array.isArray(row) || row.length < 6 || row.length > 7) throw new Unfit("step_row");
      const extra = row[6] as unknown;
      if (extra !== undefined && extra !== null) {
        if (typeof extra !== "object" || Array.isArray(extra)) throw new Unfit("step_extra");
        for (const [k, v] of Object.entries(extra as Record<string, unknown>)) if (!Object.hasOwn(STEP_EXTRA, k) || typeof v !== STEP_EXTRA[k]) throw new Unfit("step_extra");
      }
      const id = row[0];
      if (typeof id !== "string" || typeof row[1] !== "number" || !Number.isFinite(row[1]) || !STEP_RE.test(id)) throw new Unfit("step_row");
      this.dbStep.set(this.nodeOf(id, true), 1);
      this.dbSteps++;
    }
  }

  /** The entries of ONE shard number, both families already merged by pull request (lib/ledger.ts ledgerInParts). */
  addEntries(list: unknown[]): void {
    if (this.folded) throw new Error("lean fold: entries after the fold");
    let shard = -1;
    for (const x of list) {
      const e = x as Record<string, unknown> | null;
      if (!e || typeof e !== "object" || Array.isArray(e)) throw new Unfit("entry");
      // (lib/ledgercore.ts LedgerEntry, as normalizeEntry writes it: these ten keys and no other; agent and model are text or null)
      for (const k of Object.keys(e)) if (!ENTRY_KEYS.has(k)) throw new Unfit("entry_key");
      for (const k of ["agent", "model"]) if (e[k] !== null && e[k] !== undefined && typeof e[k] !== "string") throw new Unfit("entry_field");
      const { pr, kind, id, path, handle, merged_at: at, polarity, hyps } = e;
      if (typeof pr !== "number" || !Number.isInteger(pr) || pr <= 0 || pr > 99_999_999) throw new Unfit("entry_pr");
      // (readLedger merges by pull request over the whole ledger, ledgerInParts shard by shard: the same when every pull
      // request is in the shard of its number, and each number comes once)
      const k = Math.floor(pr / this.shardSize);
      if (shard < 0) { if (this.shards.has(k)) throw new Unfit("shard_twice"); this.shards.add(shard = k); }
      else if (k !== shard) throw new Unfit("shard_mixed");
      const kd = typeof kind === "string" && Object.hasOwn(KIND, kind) ? KIND[kind] : -1;
      if (kd < 0 || typeof id !== "string" || typeof path !== "string" || typeof handle !== "string") throw new Unfit("entry_field");
      if (polarity !== "proof" && polarity !== "disproof") throw new Unfit("entry_polarity");
      if (hyps !== null && hyps !== undefined && (typeof hyps !== "number" || !Number.isInteger(hyps) || hyps < 0 || hyps > 99)) throw new Unfit("entry_hyps");
      // (the fold's order is the dates' as text: the same as their order as instants only in toISOString's form)
      const ms = typeof at === "string" && at.length === 24 ? Date.parse(at) : NaN;
      if (!Number.isFinite(ms) || new Date(ms).toISOString() !== at) throw new Unfit("entry_date");
      const i = this.entries++;
      this.ePr.set(i, pr);
      this.eKind.set(i, kd);
      this.ePol.set(i, polarity === "disproof" ? 1 : 0);
      this.eHyps.set(i, hyps === null || hyps === undefined ? -1 : hyps);
      this.eMs.set(i, ms);
      const key = handle.toLowerCase();
      let w = this.who.get(key);
      if (w === undefined) this.who.set(key, w = this.who.size);
      this.eWho.set(i, w);
      if (kd === 1) {
        const m = REDUCTION_FILE_RE.exec(path);
        if (m && !canonical(m[2])) throw new Unfit("id_number");
        this.eNode.set(i, m ? this.nodeOf(m[1], true) : -1);
        this.eNum.set(i, m ? Number(m[2]) : 0);
      } else this.eNode.set(i, this.nodeOf(id, true));
    }
  }

  /** computeWorld's fold, for the first solves alone. others: the people of the credits that are not in the ledger (physics,
   * computer science), who count among the contributors. */
  fold(others: Iterable<string> = []): void {
    if (this.folded) throw new Error("lean fold: folded twice");
    this.folded = true;
    const n = this.entries, ms = this.eMs.a, prs = this.ePr.a;
    const order = new Int32Array(n);
    for (let i = 0; i < n; i++) order[i] = i;
    order.sort((a, b) => ms[a] - ms[b] || prs[a] - prs[b]);
    const formalized = bytes(), perTarget = bytes();
    const ledgerStep = bytes(), accepted = bytes(), settled = bytes(), hypsOf = bytes(), redPr = ints();
    const problem = (node: number) => this.problem(this.idOf(node));
    const solved = (id: string) => { const node = this.nodeOf(id, false); return node >= 0 && this.first.get(node) >= 0; };
    const add = (node: number, disproof: number, at: number, pr: number, closed: number) => {
      const f = this.firsts++;
      this.first.set(node, f);
      this.fNode.set(f, node); this.fPol.set(f, disproof); this.fMs.set(f, at); this.fPr.set(f, pr); this.fClosed.set(f, closed);
    };
    const dbHyps = (r: number) => { let c = 0; for (let k = 1; k <= 4; k++) { const s = this.rStep.get(r * 4 + k - 1); if (s >= 0 && this.dbStep.get(s)) c++; } return c; };
    for (let o = 0; o < n; o++) {
      const i = order[o], kind = this.eKind.a[i], node = this.eNode.a[i];
      if (kind === 2) { // statement
        if (problem(node)) formalized.set(node, 1);
        continue;
      }
      if (kind === 3) continue; // shorter
      if (kind === 1) { // reduction
        if (node < 0) continue;
        const target = node;
        if (!problem(target) && !this.dbStep.get(target) && !ledgerStep.get(target)) continue; // unknown_target
        const r = this.red(target, this.eNum.a[i], true);
        if (accepted.get(r)) continue;
        const h = this.eHyps.a[i], count = h >= 0 ? h : dbHyps(r);
        if (count < 2 || count > 4) continue; // bad_reduction
        if (perTarget.get(target) >= 3) continue; // too_many_reductions
        perTarget.set(target, perTarget.get(target) + 1);
        accepted.set(r, 1);
        hypsOf.set(r, count);
        redPr.set(r, prs[i]);
        if (settledBefore(this.idOf(target), new Date(ms[i]).toISOString(), solved, this.settledFrom)) settled.set(r, 1);
        for (let k = 1; k <= count; k++) ledgerStep.set(this.step(r, k, true), 1);
        continue;
      }
      // A proof (or a disproof).
      const p = problem(node), kindOf = p ? (p.kind === "unformalized" && formalized.get(node) ? "open" : p.kind) : null;
      if (kindOf) {
        if (kindOf === "unformalized") continue; // not_formalized_yet
      } else if (!(this.nRed.get(node) >= 0 && (this.dbStep.get(node) || ledgerStep.get(node)))) continue; // unknown_problem, unknown_step
      if (this.first.get(node) >= 0) continue;
      add(node, this.ePol.a[i], ms[i], prs[i], 0);
      // Climb: a closed step may close its parent, which may itself be a step.
      let cur = node;
      for (let guard = 0; guard < 100; guard++) {
        if (!ledgerStep.get(cur)) break;
        const r = this.nRed.get(cur);
        if (settled.get(r)) break;
        let all = true;
        for (let k = 1, c = hypsOf.get(r); k <= c && all; k++) {
          const f = this.first.get(this.rStep.get(r * 4 + k - 1));
          all = f >= 0 && !this.fPol.get(f);
        }
        const target = this.rTarget.get(r);
        if (!all || this.first.get(target) >= 0) break;
        add(target, 0, ms[i], redPr.get(r), 1);
        cur = target;
      }
    }
    const people = new Set<number | string>();
    for (let i = 0; i < n; i++) people.add(this.eWho.a[i]);
    for (const h of others) { const w = this.who.get(h.toLowerCase()); people.add(w === undefined ? h.toLowerCase() : w); }
    this.handles = people.size;
    this.who.clear();
    // (the entries are not looked at again)
    for (const c of [this.ePr, this.eKind, this.eNode, this.eNum, this.eHyps, this.ePol, this.eMs, this.eWho]) (c as { a: unknown }).a = new (c.a.constructor as { new(n: number): unknown })(0);
    let top = 0;
    for (let f = 0; f < this.firsts; f++) top = Math.max(top, this.fPr.a[f]);
    this.dbPr = new Uint8Array(top + 1);
  }

  /** One solution of the database's list: its problem, and its pull request as lib/ledgercore.ts prKey gives it. */
  markSolved(problemId: unknown, prKey: unknown): void {
    if (!this.folded) throw new Error("lean fold: solutions before the fold");
    if (typeof problemId !== "string" || typeof prKey !== "string") throw new Unfit("solved_row");
    this.dbRows++;
    const node = this.nodeOf(problemId, false);
    if (node >= 0) this.dbSolved.set(node, 1);
    const m = /^(\d{1,8})(#closed)?$/.exec(prKey);
    if (!m || !canonical(m[1])) return; // (no pull request of the ledger is written that way)
    const pr = Number(m[1]);
    if (pr < this.dbPr.length) this.dbPr[pr] |= m[2] ? 2 : 1;
  }

  /** extraCredits, for the catalogue's problems and the steps: the first solves the database's list does not have, in the fold's order. */
  extras(): LeanFirst[] {
    const out: LeanFirst[] = [];
    for (let f = 0; f < this.firsts; f++) {
      const node = this.fNode.a[f];
      if (this.dbSolved.get(node) || this.dbPr[this.fPr.a[f]] & (this.fClosed.a[f] ? 2 : 1)) continue;
      out.push({ problem_id: this.idOf(node), polarity: this.fPol.a[f] ? "disproof" : "proof", created_at: new Date(this.fMs.a[f]).toISOString() });
    }
    return out;
  }

  /** Every first solve, in the fold's order (tests). */
  allFirsts(): (LeanFirst & { pr: string })[] {
    return Array.from({ length: this.firsts }, (_, f) => ({
      problem_id: this.idOf(this.fNode.a[f]), polarity: this.fPol.a[f] ? "disproof" : "proof", created_at: new Date(this.fMs.a[f]).toISOString(),
      pr: `${this.fPr.a[f]}${this.fClosed.a[f] ? "#closed" : ""}`,
    }));
  }
}
