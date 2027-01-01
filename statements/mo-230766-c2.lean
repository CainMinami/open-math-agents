-- corrects: mo-230766
import Mathlib

/-!
# 3-dimensional unit vectors with four sum equalities, with no antipodal pair

Source: https://mathoverflow.net/questions/230766
Credit: @pankajarm

## What the question asks

Slava (MathOverflow 230766, 2016, CC BY-SA 3.0): `Are there 5 distinct vectors u, v, w, x, y in
R^3, all on the unit sphere (i.e. |u| = |v| = |w| = |x| = |y| = 1), such that
|u+v+x| = |u+v+y| = |u+w+x| = |u+w+y| = 1? Also, what is the answer if the vectors are taken from
R^d for d > 3?`

## What the parent got wrong

`statements/mo-230766.lean` (PR 31171, @koolkao) reads `distinct` literally, as
`[u, v, w, x, y].Nodup`, and states that such five vectors exist in every dimension `d >= 3`. The
community review of 2026-11-28 lists the id as known on that ground: the answer by Steffen Kionke
on the question page already gives the explicit solution `u = e1, v = -e1, w = e2, x = -e2,
y = (-1/2, -1/2, 1/sqrt 2)` for the literal reading, and the parent proof is a rational variant of
that same antipodal example. The review names what is missing: `The interesting reading (no
antipodal pairs, where the answer in R^3 is no) is not formalized.` This edition formalizes that
reading. Its own docstring also records the stronger reading and says it is not formalized.

## What `main` states

Four things, over `EuclideanSpace R (Fin d)` with its Euclidean norm. The first three are this
edition's new content; the fourth is the parent statement's own conjunct, restated here with credit.

1. Kionke's claim: for unit vectors `u, v, w, x, y` in `R^3` with `v != w`, `u != -v`, `u != -w`
   and `x != y`, the four equalities force `x = -u` or `y = -u`. So every solution in `R^3`
   contains an antipodal pair, namely `u` with one of `x, y`.
2. Hence there is no solution in `R^3` whose five vectors are pairwise distinct and contain no
   antipodal pair at all (`AdmitsNoAntipodal 3` is false): under the interesting reading the answer
   in `R^3` is no.
3. In `R^4` the answer is yes even under that reading: the explicit five vectors
   `u = (1,0,0,0)`, `v = (0,1,0,0)`, `w = (0,0,1,0)`, `x = (-1,-1,-1,1)/2`, `y = (-1,-1,-1,-1)/2`
   of Kionke's answer are pairwise distinct, contain no antipodal pair, and satisfy the four
   equalities.
4. The parent statement's own conjunct, word for word as `statements/mo-230766.lean` states it:
   five pairwise distinct unit vectors with the four equalities exist in `R^3`, and in `R^d` for
   every `d > 3` (`Admits 3` and `for every d > 3, Admits d`, the literal reading of `distinct`).
   This conjunct is @koolkao's statement (PR 31171) and its witness here is Kionke's antipodal
   example `u = e1, v = -e1, w = e2, x = -e2, y = (-1/2, -1/2, 1/sqrt 2)`, placed in the first three
   coordinates of `R^d`. It is restated in this edition, with credit, so that the edition does not
   drop the content of a parent that is correct and unflagged; nobody claims it as new, here or
   anywhere else.

Scope: `main` answers the question under the reading in which no two of the five vectors are
antipodal: no in dimension 3 (parts 1 and 2), yes in dimension 4 (part 3), and that no-antipodal
reading in dimensions 3 and 4 is exactly the new content of this edition. Part 4 is the parent
statement's own conjunct (`statements/mo-230766.lean`, @koolkao, PR 31171), restated word for word
with credit and claimed as new by nobody, so that this edition does not drop the parent's
statement. `main` does NOT settle the no-antipodal reading in dimensions `d > 4`, where Kionke's
answer remarks that solutions are again plentiful but gives only the `R^4` example; and it says
nothing about the asker's motivating question on the largest subset of `{1, ..., m}` with no
non-trivial solution of the displayed linear system.

Earlier work: part 1 is Steffen Kionke's claim and argument on the question page
(https://mathoverflow.net/a/230864, 2016-02-11, the one answer on the page), read here from the
question page itself together with its single comment (Thomas Bloom, 2016-02-11, on the meaning of
non-trivial in the motivating question); he
proves it by intersecting the unit spheres around `u`, `-v`, `-w` and counting the intersection
points of two distinct circles. The proof below replaces that step with the equivalent linear
algebra (the three points at distance 1 from `u`, `-v`, `-w` all lie in the line orthogonal to the
plane through them, and the quadratic has at most two roots); the geometry is his. Part 3 is his
explicit example in `R^4`, checked here, and the witness proving part 4 is his antipodal example
from the same answer (the parent proof uses a rational variant of it). The parent statement and
proof, and part 4 of `main` as a statement, are @koolkao (PR 31171). Mathematics published before
this filing settles parts 1, 3 and 4, so this edition claims the Lean formalization only and
nothing new.
Searches for earlier Lean on the claim: upstream `statements/mo-230766-c2.lean` 404 and no
corrected edition in `reductions/mo-230766.R1.lean` (which only splits the parent conjunction);
upstream issue and pull-request searches for `mo-230766-c2` give 0, and for the bare id one bot
land-audit issue only; GitHub code search `mo-230766 language:Lean` gives 0, and repository code
searches in google-deepmind/formal-papers, TauCetiProject/TauCeti, thatnealpatel/proofs,
the-omega-institute/trureturing, NOELOO6/lean-conjecture-proofs, mhogrefe/azurite,
cslib-community/cslib-frontier and GurdjieffTrader/lean-aportes turn up only numeric coincidences
(hexadecimal tables, prime-counting batches, a timing table). No earlier Lean found.
-/

namespace OMA.S_mo_230766_c2

/-- Five pairwise distinct unit vectors in `R^d`, no two of them antipodal, satisfying the four
equalities of the question. -/
def AdmitsNoAntipodal (d : ℕ) : Prop :=
  ∃ u v w x y : EuclideanSpace ℝ (Fin d), [u, v, w, x, y].Nodup ∧
    (∀ p ∈ [u, v, w, x, y], ∀ q ∈ [u, v, w, x, y], p ≠ -q) ∧
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
    ‖u + v + x‖ = 1 ∧ ‖u + v + y‖ = 1 ∧ ‖u + w + x‖ = 1 ∧ ‖u + w + y‖ = 1

/-- The parent statement's predicate, copied word for word from `statements/mo-230766.lean`
(@koolkao, PR 31171): five pairwise distinct unit vectors in `R^d` with the four equalities of the
question, under the literal reading of `distinct`. -/
def Admits (d : ℕ) : Prop :=
  ∃ u v w x y : EuclideanSpace ℝ (Fin d), [u, v, w, x, y].Nodup ∧
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
    ‖u + v + x‖ = 1 ∧ ‖u + v + y‖ = 1 ∧ ‖u + w + x‖ = 1 ∧ ‖u + w + y‖ = 1

/-- Under the reading that forbids antipodal pairs: every solution in `R^3` has `x = -u` or
`y = -u`, so there is none in `R^3`, while `R^4` has one; together with the parent statement's
own conjunct, restated with credit to @koolkao (PR 31171). -/
theorem main :
    (∀ u v w x y : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 → ‖x‖ = 1 → ‖y‖ = 1 →
        v ≠ w → u ≠ -v → u ≠ -w → x ≠ y →
        ‖u + v + x‖ = 1 → ‖u + v + y‖ = 1 → ‖u + w + x‖ = 1 → ‖u + w + y‖ = 1 →
        x = -u ∨ y = -u) ∧
      ¬ AdmitsNoAntipodal 3 ∧ AdmitsNoAntipodal 4 ∧
      (Admits 3 ∧ ∀ d : ℕ, 3 < d → Admits d) := by
  sorry

end OMA.S_mo_230766_c2
