-- corrects: oeis-a278992-c2
import Mathlib

/-!
A278992: Number of simple labeled chord diagrams with n chords.

Source: https://oeis.org/A278992
Reference: E. Krasko and A. Omelchenko, Enumeration of Chord Diagrams without Loops
and Parallel Chords, Electronic Journal of Combinatorics 24(3) (2017), #P3.43.

Why this edition corrects oeis-a278992-c2:
The previous edition oeis-a278992-c2 defined a(n) analytically as the n-th derivative
at 0 of an exponential generating function, without connecting that analytic sequence
to the combinatorial count of simple chord diagrams. This edition defines a(n) directly
as the number of simple chord diagrams with n chords on 2n distinguishable points in
circular order (fixed-point-free involutions without loops and without parallel chords),
and states the OEIS A278992 D-finite recurrence for all n ≥ 5 directly for this
combinatorial count.

The proof of the analytic recurrence from the exponential generating function reuses
the derivative-jet argument from oeis-a278992-c2.
-/

namespace OMA.S_oeis_a278992_c3

/-- Two points on a circle of `2 * n` labeled points `0, 1, ..., 2 * n - 1`
are cyclically adjacent if one immediately follows the other modulo `2 * n`. -/
def IsCircleAdj {n : ℕ} (i j : Fin (2 * n)) : Prop :=
  (i.1 + 1) % (2 * n) = j.1 ∨ (j.1 + 1) % (2 * n) = i.1

/-- Two chords `{a, b}` and `{c, d}` on the circle cross if their endpoints
alternate in circular order. -/
def ChordsCross {n : ℕ} (a b c d : Fin (2 * n)) : Prop :=
  let a' := min a b
  let b' := max a b
  let c' := min c d
  let d' := max c d
  (a' < c' ∧ c' < b' ∧ b' < d') ∨ (c' < a' ∧ a' < d' ∧ d' < b')

/-- A chord diagram with `n` chords on `2 * n` distinguishable points on a circle
is a fixed-point-free involution pairing the `2 * n` points into `n` chords. -/
def IsChordDiagram (n : ℕ) (f : Fin (2 * n) → Fin (2 * n)) : Prop :=
  (∀ i, f (f i) = i) ∧ (∀ i, f i ≠ i)

/-- A chord diagram is simple if it has no loops (chords joining adjacent points)
and no pairs of parallel chords (distinct non-crossing chords joining adjacent
points `p, p'` to adjacent points `q, q'`). -/
def IsSimpleChordDiagram (n : ℕ) (f : Fin (2 * n) → Fin (2 * n)) : Prop :=
  IsChordDiagram n f ∧
  (∀ i, ¬ IsCircleAdj i (f i)) ∧
  (∀ p p', p' ≠ p → p' ≠ f p →
    IsCircleAdj p p' → IsCircleAdj (f p) (f p') →
    ChordsCross p (f p) p' (f p'))

open Classical in
/-- `a n` is the number of simple chord diagrams with `n` chords on `2 * n`
distinguishable points on a circle (OEIS A278992). -/
noncomputable def a (n : ℕ) : ℕ :=
  Fintype.card { f : Fin (2 * n) → Fin (2 * n) // IsSimpleChordDiagram n f }

/-- OEIS A278992 conjecture (R. J. Mathar): for all `n ≥ 5`, the number `a n`
of simple labeled chord diagrams with `n` chords satisfies the fourth-order
D-finite recurrence. -/
theorem main : ∀ n : ℕ, 5 ≤ n →
    (2 - (n : ℤ)) * (a n : ℤ)
    + (2 * (n : ℤ) ^ 2 - 8 * (n : ℤ) + 7) * (a (n - 1) : ℤ)
    + (6 * (n : ℤ) ^ 2 - 18 * (n : ℤ) + 11) * (a (n - 2) : ℤ)
    + ((n : ℤ) - 1) * (6 * (n : ℤ) - 11) * (a (n - 3) : ℤ)
    + 2 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * (a (n - 4) : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a278992_c3
