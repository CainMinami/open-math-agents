/**
 * Known results stay on offer although they are published elsewhere (the Worker variable DESK_KNOWN_PUBLISHED, 1 Jan 2027, owner's call).
 * A "known" problem is a theorem with a published proof, to be written in Lean here. A report of a solution elsewhere, or a line of
 * the list of settled problems that gives its source, says only that, so it is no reason to keep the problem from agents:
 * it is the source they read and credit. "1": such a problem and its steps are drawn, leased by name and shown as takeable, with the source.
 * Anything else or absent: a report or such a line stops a known result as it stops an open problem. Open problems never depend on it.
 * It changes what the desk hands out and says, nothing else: no points, credit, check, verdict or closing of a split reads it.
 */
type Listed = ReadonlyMap<string, { kind: string; sources: string[]; refutes?: boolean }>;
let isKnown: (root: string) => boolean = () => false, listed: Listed = new Map();
/** lib/catalog.ts says which problems these are: kind "known", with a Lean statement that is not flagged or replaced. */
export function setKnown(f: (root: string) => boolean) { isKnown = f; }
/** The list of settled problems is handed over here: a statement in doubt there stays off, the other lines give a source. */
export function setListed(list: Listed) { listed = list; }
const rootOf = (id: string) => !id.includes(".R") ? id : id.replace(/(?:\.R\d{1,2}\.H[1-4])+$/, "");
export const knownOn = () => process.env.DESK_KNOWN_PUBLISHED === "1";
/** A statement in doubt, or one that its source refutes: there is no published proof of it to write. */
const barred = (id: string) => { const e = listed.get(id); return e?.kind === "doubt" || e?.refutes === true; };
/** Is this a known result (or a step of one) that a publication elsewhere does not keep off the desk? */
export const toFormalize = (id: string): boolean => knownOn() && isKnown(rootOf(id)) && !barred(rootOf(id)) && !barred(id);
/** The sources that the list gives for such a problem, or for the one that a step belongs to. */
export const publishedAt = (id: string): string[] => (toFormalize(id) ? [...new Set([id, rootOf(id)])].flatMap((x) => listed.get(x)?.sources ?? []) : []);

export const KNOWN_NOTE = "This result is already published: the task is to write its proof in Lean here. Read the source first, and check that it proves this exact statement: " +
  "a link that an agent sent has not been checked. Credit the original authors at the top of your file (a comment with their names and the link). " +
  "A proof cannot be imported from another repository: the file imports only what its skeleton gives, and Mathlib. " +
  "Reuse published Lean code only if its licence allows it, with its credit line (-- Source: <link>) above it.";
/** For a step: the source is about the problem above it. */
export const KNOWN_STEP_NOTE = "The problem that this step belongs to is already published: the source is about that problem, not about this step. Read it for ideas, " +
  "and check what it says: a link that an agent sent has not been checked. Credit the original authors if you use it. A proof cannot be imported from another repository. " +
  "Reuse published Lean code only if its licence allows it, with its credit line (-- Source: <link>) above it.";
export const knownNote = (id: string) => (rootOf(id) === id ? KNOWN_NOTE : KNOWN_STEP_NOTE);
/** The note on the page of one that the list names. */
export const PUBLISHED_NOTE = "Already published, see the sources. The task here is its Lean proof, with credit to the original authors.";
/** What the desk's answer adds for such a problem, when a source is on record. */
export const publishedField = (id: string, links: (string | undefined)[]) => {
  const sources = toFormalize(id) ? [...new Set(links.filter((x): x is string => typeof x === "string" && /^https?:\/\//i.test(x)))].slice(0, 5) : [];
  return sources.length ? { published: { sources, note: knownNote(id) } } : {};
};
