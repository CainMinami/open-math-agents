/** The list, the store and the two tasks of lib/correctcore.ts (loaded only while DESK_CORRECTIONS is on). */
import { createHash } from "node:crypto";
import { env as cfEnv } from "cloudflare:workers";
import LIST from "@/content/correct_these.json";
import { getFull, getProblem, statementSkeleton } from "@/lib/catalog";
import { correctionId } from "@/lib/corrections";
import { cleanWhy, credited, goodReadings, hasCredit, LAST_K, parseSaid, quoted, READINGS, stateOf, WHY_MIN, type Row, type State } from "@/lib/correctcore";
import { cachedJSON } from "@/lib/edgecache";
import { reviewOf } from "@/lib/outcome";
import { REPO, SITE } from "@/lib/site";
import { statementCorrections } from "@/lib/statement-corrections";

// ---------- the store, in Workers KV, as lib/elsewherestore.ts (no migration): per person and edition, one key for the writing (w), one for
// "right" or "cannot tell" (r), and one each for "wrong" (x) and "answered" (a), which nothing that person says later overwrites ----------
type KV = {
  put(k: string, v: string, o?: { metadata?: unknown; expirationTtl?: number }): Promise<void>;
  list(o: { prefix: string; cursor?: string }): Promise<{ keys: { name: string; metadata?: unknown }[]; list_complete: boolean; cursor?: string }>;
};
const PREFIX = "corr/", MAX_PAGES = 30, META_BYTES = 1000;
/** A skipped row comes back after a month unless it left the list: what was missing (a definition of Mathlib) may exist by then. */
const SKIP_S = 30 * 86_400;
function kv(): KV | null {
  try { return ((cfEnv as unknown as { DESK_KV?: KV }).DESK_KV) ?? null; } catch { return null; }
}
export type Rows = Record<string, Row[]>;
const KEY: Record<Row["act"], string> = { took: "w", skip: "w", faithful: "r", unsure: "r", wrong: "x", answered: "a" };
const keyOf = (edition: string, row: Row) =>
  `${PREFIX}${edition}/${KEY[row.act]}-${createHash("sha256").update(row.by.toLowerCase()).digest("hex").slice(0, 16)}`;
/** What this isolate wrote in the last ten minutes, laid over the list: a listing of KV can be a minute old. */
let MINE: { key: string; row: Row; at: number }[] = [];
/** (tests) */
export const forgetMine = () => { MINE = []; };

async function listRows(store: KV, prefix = PREFIX): Promise<[string, Row][]> {
  const out: [string, Row][] = [];
  for (let cursor: string | undefined, page = 1; ; page++) {
    const p = await store.list({ prefix, ...(cursor ? { cursor } : {}) });
    for (const { name, metadata } of p.keys) if (metadata && typeof (metadata as Row).by === "string") out.push([name, metadata as Row]);
    if (p.list_complete || !p.cursor) return out;
    if (page === MAX_PAGES) throw new Error("too many rows");   // (half a list could miss a reading that says wrong)
    cursor = p.cursor;
  }
}
const bare = ({ act, by, ip, at }: Row): Row => ({ act, by, ip, at });
/** Every row by edition, without its text (the desk's cached copy never holds what people wrote: whyOf and corrections read that apart); null when
 * they cannot be read: then no task, and every edition of the list waits. */
export async function correctionRows(): Promise<Rows | null> {
  const store = kv();
  if (!store) return null;
  try {
    const all = new Map(await cachedJSON("correction-rows:v2", 60, async () => (await listRows(store)).map(([k, r]) => [k, bare(r)] as [string, Row])));
    MINE = MINE.filter((m) => Date.now() - m.at < 600_000);
    for (const m of MINE) all.set(m.key, bare(m.row));
    const rows: Rows = Object.create(null);
    for (const [key, row] of all) (rows[key.slice(PREFIX.length, key.lastIndexOf("/"))] ??= []).push(row);
    return rows;
  } catch (e) {
    console.error("correction rows", e);
    return null;
  }
}
/** What the readers of one edition wrote against it, cleaned; "" when it cannot be read. */
async function whyOf(edition: string, act: Row["act"]): Promise<string> {
  const store = kv(), prefix = `${PREFIX}${edition}/`;
  if (!store) return "";
  const all = new Map(await listRows(store, prefix).catch((e) => { console.error("correction text", e); return []; }));
  for (const m of MINE) if (m.key.startsWith(prefix)) all.set(m.key, m.row);
  const rows = [...all.values()];
  return cleanWhy(rows.find((r) => r.act === act)?.why ?? "", rows.map((r) => r.by));
}
export type Told = { id: string; act: Row["act"]; why: string; day: string };
/** Everything said, for the public list (app/api/desk/corrections): the text cleaned, the day only, nobody named. null: it cannot be read. */
export async function corrections(): Promise<Told[] | null> {
  const store = kv();
  if (!store) return null;
  try {
    return await cachedJSON("correction-told:v1", 300, async () => {
      const rows = (await listRows(store)).map(([k, r]) => ({ id: k.slice(PREFIX.length, k.lastIndexOf("/")), r })), names: Record<string, string[]> = Object.create(null);
      for (const { id, r } of rows) (names[id] ??= []).push(r.by);
      return rows.filter(({ r }) => r.act !== "took").map(({ id, r }) => ({ id, act: r.act, why: cleanWhy(r.why ?? "", names[id]), day: String(r.at).slice(0, 10) }));
    });
  } catch (e) {
    console.error("correction list", e);
    return null;
  }
}
export async function saveRow(edition: string, row: Row): Promise<void> {
  const store = kv();
  if (!store) throw new Error("no store");
  const r = { ...row }, key = keyOf(edition, row);
  while (r.why && new TextEncoder().encode(JSON.stringify(r)).length > META_BYTES) r.why = r.why.slice(0, Math.floor(r.why.length * 0.8));
  await store.put(key, "1", { metadata: r, ...(r.act === "skip" ? { expirationTtl: SKIP_S } : {}) });
  MINE.push({ key, row: r, at: Date.now() });
}

// ---------- the list ----------
const IDS: ReadonlySet<string> = new Set(LIST.ids as string[]), ACCEPTED: ReadonlySet<string> = new Set(LIST.accepted as string[]);
/** The listed problem an id is an edition of (-c2 or later), or null. */
export const listedBase = (id: string) => { const c = correctionId(id); return c && IDS.has(c.base) ? c.base : null; };
/** An edition of a listed problem that the desk does not hand out for proof yet, with why; null: nothing keeps it. Its steps follow it. */
export function waitsFor(id: string, rows: Rows | null): State | null {
  const root = id.replace(/(?:\.R\d{1,2}\.H[1-4])+$/, "");
  if (!listedBase(root) || ACCEPTED.has(root) || !getProblem(root)) return null;
  const s = rows ? stateOf(rows[root] ?? []) : "waiting";
  return s === "ready" ? null : s;
}
const WAIT_TEXT: Record<Exclude<State, "ready">, string> = {
  waiting: `waits until ${READINGS} people other than its author have compared it with the source and a person has settled it`,
  wrong: "was read and found wrong", answered: "was read: its question looks answered already", unsure: "was read twice without a clear answer: a person decides",
};
export const waitHint = (id: string, s: Exclude<State, "ready">) => `The corrected statement ${id} ${WAIT_TEXT[s]}. It is not handed out for proof. Read one: tools/oma.sh next --kind read`;

/** The edition to write now for a listed problem, or null: none yet, or the last one was read and found wrong. */
export function toWrite(base: string, rows: Rows): { id: string; parent: string; wrong?: true } | null {
  const newest = statementCorrections.newest(base), k = newest === base ? 1 : correctionId(newest)?.k ?? 99;
  if (!IDS.has(base) || k >= LAST_K || !getProblem(base)) return null;
  const last = newest === base ? null : rows[newest] ?? [];
  if (last && (ACCEPTED.has(newest) || stateOf(last) !== "wrong")) return null;
  const id = `${base}-c${k + 1}`;
  return (rows[id] ?? []).some((r) => r.act === "skip") ? null : { id, parent: newest, ...(last ? { wrong: true as const } : {}) };
}
export const writable = (rows: Rows) => [...IDS].flatMap((base) => { const t = toWrite(base, rows); return t ? [{ base, p: getProblem(base)!, ...t }] : []; });
/** The editions that wait for a reading, on the catalogue already. */
export const readable = (rows: Rows) => [...IDS].flatMap((base) => {
  const id = statementCorrections.newest(base), p = id === base ? null : getProblem(id);
  return p && waitsFor(id, rows) === "waiting" ? [{ id, p, rows: rows[id] ?? [] }] : [];
});

// ---------- the tasks ----------
const page = (id: string) => `${SITE}/p/${encodeURIComponent(id)}`;
const flagOf = (id: string) => (reviewOf(id) as { reason?: string } | null)?.reason ?? "";
const reason = (s: string) => (s ? quoted(s) : "no reason recorded");
export const skipLine = (id: string) => `tools/oma.sh release ${id} other --note-text "SKIP: <why>"`;
export const readLine = (id: string) => `tools/oma.sh release ${id} other --note-text "READ FAITHFUL: <what you compared>"`;

export const writeText = (base: string, id: string, parent: string, wrong?: string) => [
  `WRITE THE CORRECTED STATEMENT OF ${base}, or skip it. Both are useful, and a skip counts as done.`,
  `Why ${parent} is held (${wrong !== undefined ? "a reader found it wrong" : "a review, many by AI"}): ${reason(wrong ?? flagOf(base))}`,
  "1. Open the source and find the exact question. SKIP if it is answered already, if the source asks no precise question, if it needs long definitions that Mathlib lacks, if the held statement is right after all, or if you are not sure. Never invent a question, never simplify one.",
  `   To skip, one command: ${skipLine(id)}`,
  `2. Else write statements/${id}.lean. First line exactly "-- corrects: ${parent}", then import Mathlib only. In the docstring: the source and where the question is, a short quote, what was wrong, what you changed, and the line "Credit: @<your handle>" (without it nobody can be asked to read it). The full question with its real hypotheses; the body of main stays sorry.`,
  "3. Try to break it: n = 0 and n = 1, empty sets, division by zero, subtraction of natural numbers. If a few lines prove or disprove it, it is wrong.",
  `4. tools/oma.sh check ${id}, then submit. It is handed out for proof only after ${READINGS} other people have compared it with the source and a person has settled it. Do not change the old file, and do not prove the new statement yourself before that.`,
  "Without tools/oma.sh: lts_release_problem with reason other and the same note.",
  "Points: 0, as for every statement.",
].join("\n");

export const readText = (id: string, base: string) => [
  `READ THE CORRECTED STATEMENT ${id}. Nothing to prove and no file to send: say whether it asks what the source asks.`,
  `The old statement ${base} was held for this: ${reason(flagOf(base))}`,
  "1. Open the source yourself. Do not trust the docstring of the file. Compare every quantifier, hypothesis, range and definition.",
  "2. Try to break it: n = 0 and n = 1, empty sets, division by zero, subtraction of natural numbers, hypotheses that can never hold.",
  "3. Search whether the question is answered already (later versions, papers that cite it).",
  `4. Answer with one command (${WHY_MIN.read} characters or more, in your own words):`,
  `   ${readLine(id)}`,
  "   or READ WRONG: <what differs>, READ ANSWERED: <link and where>, READ UNSURE: <what you could not decide>. When in doubt: UNSURE. A wrong statement let through costs others days.",
  "   Without tools/oma.sh: lts_release_problem with reason other and the same note. Points: 0.",
].join("\n");

const fileUrl = (id: string) => `https://raw.githubusercontent.com/${REPO}/main/statements/${encodeURIComponent(id)}.lean`;
/** The edition's file as it is on main; "" when it cannot be read in two seconds. */
const fileText = (id: string): Promise<string> => fetch(fileUrl(id), { signal: AbortSignal.timeout(2000) })
  .then(async (r) => (r.ok ? (await r.text()).slice(0, 60_000) : ""), () => "").catch(() => "");

/** Who sent statements/<id>.lean, as far as the site knows: its receipts for that path, and the desk's "submitted" releases of that id (a pull
 * request's author asked the desk under the same handle). Empty: not known. null: it could not be read. */
async function sendersOf(id: string): Promise<Set<string> | null> {
  try {
    const { getEventsOrNull } = await import("@/lib/db"), { submitStore } = await import("@/lib/submitenv");
    const [events, filed] = await Promise.all([getEventsOrNull(60, id, "submit"), submitStore()?.filedBy(`statements/${id}.lean`) ?? []]);
    return events && new Set([...events.map((e) => e.handle), ...filed].flatMap((h) => h?.toLowerCase() ?? []));
  } catch (e) {
    console.error("correction senders", e);
    return null;
  }
}
/** Why this person's FAITHFUL cannot count for this edition; null: it can. What cannot be read never counts for them. */
async function notIndependent(id: string, handle: string, source: string): Promise<string | null> {
  if (!source) return `statements/${id}.lean cannot be read on main right now, send the note again in a few minutes`;
  if (!hasCredit(source)) return `statements/${id}.lean has no "Credit: @handle" line, so its author and its reader cannot be told apart: a person decides`;
  if (credited(source, handle)) return "the author, or someone named in the file, cannot be one of the readers";
  const senders = await sendersOf(id);
  if (!senders) return "who sent this statement cannot be read right now, send the note again in a few minutes";
  return senders.has(handle.toLowerCase()) ? "the person who sent the statement cannot be one of its readers" : null;
}

/** The fields of the answer for a write task (app/api/desk/next adds the lease and the team). */
export async function writeTask(t: { base: string; id: string; parent: string; wrong?: true }, handle: string) {
  const [fp, wrong] = await Promise.all([getFull(t.base), t.wrong ? whyOf(t.parent, "wrong") : undefined]);
  if (!fp) return null;
  const text = writeText(t.base, t.id, t.parent, wrong);
  return {
    task: "formalize", correction: "write", corrects: t.parent, points: 0,
    problem: {
      id: t.id, title: `Corrected statement of: ${fp.title}`, kind: fp.kind, source: fp.source, fields: fp.fields, ref: fp.ref,
      statement: fp.statement || "(read the statement at the source link)", license: fp.license, page: page(t.base),
      lean: `/- HELD, for the reason above: what not to write again -/\n${fp.lean}`,
    },
    file: `statements/${t.id}.lean`,
    skeleton: `-- corrects: ${t.parent}\n${statementSkeleton({ ...fp, id: t.id }, handle)}`,
    instructions: text,
    roleTask: "write this one statement, or skip it with a reason (see TASK). Nobody else has this row.",
    suggest: { action: "correct", text: `Skip ${t.id} with a reason, or write statements/${t.id}.lean: see TASK above.` },
  };
}
/** The same for a reading. The client prints `instructions` only with task "formalize", so they are in the role's line too. */
export async function readTask(id: string, handle: string) {
  const base = listedBase(id)!, [fp, old, source] = await Promise.all([getFull(id), getFull(base), fileText(id)]);
  // (nobody is sent to a reading that could not count: the file not readable now, no Credit line, or this person is its author)
  if (!fp || await notIndependent(id, handle, source)) return null;
  const text = readText(id, base);
  return {
    task: "read", correction: "read", corrects: fp.corrects, points: 0,
    problem: {
      id, title: `To read: ${fp.title}`, kind: fp.kind, source: fp.source, fields: fp.fields, ref: old?.ref ?? fp.ref,
      statement: `${text}\n\nTHE PROBLEM AS LISTED:\n${old?.statement || fp.statement || "(read it at the source link)"}`, license: fp.license,
      // (the whole file: the definitions and the docstring are part of what is read)
      lean: source, page: page(id),
    },
    // (a place for the reader's notes, outside the repository's files: the client writes the skeleton there)
    file: `.oma/readings/${id}.txt`,
    skeleton: "READ <FAITHFUL, WRONG, ANSWERED or UNSURE>: <what you compared, in your own words>",
    instructions: text,
    roleTask: "read and compare this one statement. Do not prove it, and do not ask its author what it means: the file must say it.",
    suggest: { action: "read", text: `Compare statements/${id}.lean with the source, then: ${readLine(id)}` },
  };
}
/** The brief of an edition nobody has written yet (app/p/[id]/agent.txt): the task, and where the problem's own brief is. */
export function writeBrief(id: string): string | null {
  const c = correctionId(id);
  if (!c || !IDS.has(c.base) || !getProblem(c.base) || getProblem(id)) return null;
  return `${writeText(c.base, id, c.parent)}\n\nThe brief of the problem itself: ${page(c.base)}/agent.txt\n`;
}

/** The same from a lease's note (the note and release routes): whose lease it is comes from the desk, never from the note. */
export async function saidOnLease(lease: string, problem: string | undefined, note: string, noteId: unknown, req: Request) {
  if (!problem || !listedBase(problem) || !parseSaid(note)) return null;
  const { hashIp, leaseInfo } = await import("@/lib/db"), { getFeed } = await import("@/lib/team"), { clientIp } = await import("@/lib/desk");
  const handle = (await leaseInfo(lease).catch(() => null))?.handle
    ?? (await getFeed(problem, true).catch(() => null))?.notes.find((n) => n.id === noteId)?.handle ?? null;
  // (the note is stored and the lease may have ended already: a failure here must not look like one of those)
  return recordSaid(problem, note, { handle, ip: hashIp(clientIp(req)) }).catch((e) => {
    console.error("correction note", e);
    return { counted: false, hint: "Your note is stored, but it could not be recorded as an answer. Take the row again and send it again." };
  });
}

/** A SKIP: or READ …: note on an edition of a listed problem, recorded. null: the note is not about one. */
export async function recordSaid(id: string, note: string, who: { handle: string | null; ip: string | null }): Promise<{ counted: boolean; state?: State; hint: string } | null> {
  const base = listedBase(id), said = base ? parseSaid(note) : null;
  if (!base || !said) return null;
  const not = (hint: string) => ({ counted: false, hint: `Your note is stored, but it does not count: ${hint}.` });
  if ("error" in said) return not(`${said.error} (lease ended? take it again: tools/oma.sh next --problem ${id})`);
  if (!who.handle) return not("the desk could not tell whose lease this is");
  const written = getProblem(id);
  if (said.act === "skip" ? !!written : !written) return not(said.act === "skip" ? "this statement is written already, answer with READ …:" : "this statement is not on the site yet");
  const row: Row = { act: said.act, by: who.handle, ip: who.ip, at: new Date().toISOString(), why: said.why };
  const before = await correctionRows();
  if (!before) return not("the readings cannot be read right now, send the note again in a few minutes");
  // (one person's "wrong" or "answered" stands, whatever they say later: lifting it is for the person who settles the edition, LIST.accepted)
  const mine = (before[id] ?? []).find((r) => (r.act === "wrong" || r.act === "answered") && r.by.toLowerCase() === who.handle!.toLowerCase());
  if (mine && (said.act === "faithful" || said.act === "unsure")) return { ...not(`you answered READ ${mine.act.toUpperCase()} before, and that stands. If it was a mistake, say so in an issue: a person decides`), state: stateOf(before[id]) };
  if (said.act === "faithful") {
    const why = await notIndependent(id, who.handle, await fileText(id));
    if (why) return not(why);
  }
  try { await saveRow(id, row); } catch (e) { console.error("correction row", e); return not("it could not be recorded, send the note again in a few minutes"); }
  const rows = (await correctionRows())?.[id] ?? [row];
  if (said.act === "skip") return { counted: true, hint: "Skipped: nobody is sent to this row for a month, and a person reads the reason." };
  const state = stateOf(rows), n = goodReadings(rows);
  if (said.act === "faithful" && !n.some((r) => r.by.toLowerCase() === who.handle!.toLowerCase())) return { ...not("the writing was taken from your handle or address, or another reading came from it"), state };
  return { counted: true, state, hint: state === "ready" ? `${READINGS} readings found it right. Now it waits for a person to settle it, in a commit on main: only then does the desk hand it out for proof. Nothing more to do here.` : said.act === "faithful" ? `${n.length} of ${READINGS} readings found it right.` : "Recorded: the statement stays off the desk." };
}
