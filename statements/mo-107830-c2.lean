-- corrects: mo-107830
import Mathlib

/-!
# Problem CDU is decidable in polynomial time

Source: https://mathoverflow.net/questions/107830
Credit: @pankajarm

The question (MathOverflow 107830, asked by Martin). The cartesian union of two families of
sets A and B is the family of all unions a ∪ b with a ∈ A and b ∈ B. Problem CDU: given a
finite family C of finite sets, is C the cartesian union of two families A and B whose members
are nonempty and whose supports are disjoint? The asker writes: I'm curious whether the problem
below is NP-complete.

Scope: main states that Problem CDU is in P: a deterministic Turing machine in Mathlib's model
(`Turing.TM2ComputableInPolyTime`, input word over `Option Bool`, output one `Bool`) decides the
language `cduLanguage` within a polynomial number of steps. Since CDU has yes and no instances,
this answers the question up to P versus NP: CDU is NP-complete exactly when P = NP, so it
cannot be shown NP-complete without settling P versus NP. That consequence is not stated in
Lean here (no reductions are defined). Nothing else is claimed.

The encoding is the earlier edition's, unchanged: index the vertices by the columns of an
incidence matrix and list the rows as bits, each row ending in a delimiter (`none`). A
zero-width row is the empty set, duplicate rows are the same set, and unused columns do not
affect CDU. The language rejects malformed encodings, rows of different widths and the empty
family. Relabeling vertices and converting between this encoding and an explicit list of sets
take polynomial time.

The decision procedure (in the proof). For k = 0, 1, ..., the machine keeps the atoms of the
first k columns: the finest partition of these columns into blocks X such that the projection
of the rows to the k columns is the product of its projections to X and to the other columns.
When column k is added, an old atom that still splits the projection to k + 1 columns stays,
and all other old atoms merge with the new column. A decomposition exists exactly when at least
two atoms meet every row.

Earlier edition. The edition mo-107830 of lefttosolve2/open-math-agents (statement and proof by
@pankajarm) states only that CDU is in NP. Community review issue 265706 (CydeWeys) flagged it,
since the polynomial-time algorithm cited at https://mathoverflow.net/a/445786 already puts CDU
in P, so that the NP half misrepresents the question. This edition does not restate that
claim. The definitions `cartesianUnion`, `CDU`, `incidenceRows` and `cduLanguage` below are the
earlier edition's, word for word.

Earlier work. The answer https://mathoverflow.net/a/445786 points to P. Emelyanov, On two
kinds of dataset decomposition (ICCS 2018), and to P. Emelyanov and D. Ponomaryov, The
complexity of AND-decomposition of Boolean functions (Discrete Applied Mathematics 280
(2020)), where polynomial-time decomposition algorithms appear; review issue 265706 reads them
as putting CDU in P, while a comment under that answer (LSpice) asks what the answer is. Another
answer notes that CDU was considered in detail for clutters by Louis J. Billera (J.
Combinatorial Theory 11 (1971)), who attributes its solution to Shapley. So the result is not
new; I claim only this formalization. I found no Lean proof of it: I searched the issues and pull requests of
lefttosolve2/open-math-agents for mo-107830 (review issue 265706 and its comments, pull
requests 246843 and 250323 of evnsnclr, batch 187265), the commit receipts, the pad, all remote
branches of the project, PythonProgrammer77's research lists, and public Lean code for
cartesian union, CDU and AND-decomposition.
-/

namespace OMA.S_mo_107830_c2

def cartesianUnion {α : Type*} [DecidableEq α]
    (A B : Finset (Finset α)) : Finset (Finset α) :=
  (A.product B).image fun p => p.1 ∪ p.2

def CDU {α : Type*} [DecidableEq α] (C : Finset (Finset α)) : Prop :=
  ∃ A B : Finset (Finset α),
    A.Nonempty ∧ B.Nonempty ∧
    (∀ a ∈ A, a.Nonempty) ∧ (∀ b ∈ B, b.Nonempty) ∧
    Disjoint (A.biUnion id) (B.biUnion id) ∧ C = cartesianUnion A B

/-- The final empty segment after the row delimiter is discarded. -/
def incidenceRows (word : List (Option Bool)) : List (List Bool) :=
  ((word.splitOn none).dropLast).map (List.filterMap id)

/-- CDU on words encoding incidence matrices with one delimiter after each row. -/
def cduLanguage (word : List (Option Bool)) : Prop :=
  let rows := incidenceRows word
  let C := rows.toFinset.image fun row =>
    ((List.range row.length).filter fun i => row[i]?.getD false).toFinset
  word.getLast? = some none ∧
    (∀ row ∈ rows, row.length = (rows.headD []).length) ∧
    C.Nonempty ∧ CDU C

/-- P via a deterministic polynomial-time Turing machine that decides the language on the
input word itself, in Mathlib's TM2 model. -/
def InP {Γ : Type} [Fintype Γ] (L : List Γ → Prop) : Prop :=
  ∃ decide : List Γ → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (Computability.encodingList Γ).encode
      Computability.encodeBool decide) ∧
    ∀ word, L word ↔ decide word = true

/-- Martin, https://mathoverflow.net/questions/107830: Problem CDU, on the incidence-matrix
encoding of the earlier edition, is decidable in polynomial time. -/
theorem main : InP cduLanguage := by
  sorry

end OMA.S_mo_107830_c2
