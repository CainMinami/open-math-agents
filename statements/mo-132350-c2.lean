-- corrects: mo-132350
import Mathlib

/-! # Axis-aligned hypercube intersection bounds in arbitrary dimension

Source: https://mathoverflow.net/questions/132350
Credit: @yhay81

For axis-aligned hypercubes in `ℝ^d` (`Cube d`, given by center `c : Fin d → ℝ` and
half-side `r > 0`), call two hypercubes overlapping (`hit`) if `|a.c k - b.c k| < a.r + b.r`
for every coordinate `k : Fin d`, and touching (`touch`) if `|a.c k - b.c k| ≤ a.r + b.r`
for every `k`.

This corrected edition generalizes the hardcoded 2-dimensional square bound (`n ≤ 4`) in
`mo-132350` to all dimensions `d : ℕ`, and states:
1. For every `d : ℕ`, at most `2 ^ d` pairwise non-overlapping (`¬ hit`) hypercubes of
   half-side at least `a.r` can overlap (`hit`) a given hypercube `a`.
2. For boundary-inclusive touching (`touch`), the `2 ^ d` bound holds if and only if
   `d = 0` (for every `d ≥ 1`, the `3 ^ d > 2 ^ d` unit hypercubes with centers in
   `{-2, 0, 2}^d` all touch the unit hypercube at `0` without overlapping each other).

Not covered: general axis-aligned rectangles/boxes with unequal side lengths.
-/

namespace OMA.S_mo_132350_c2

/-- An axis-aligned hypercube in `ℝ^d` with center `c` and half-side `r > 0`. -/
structure Cube (d : ℕ) where
  c : Fin d → ℝ
  r : ℝ
  pos : 0 < r

/-- Positive-volume overlap of two axis-aligned hypercubes in `ℝ^d`. -/
def hit {d : ℕ} (a b : Cube d) : Prop :=
  ∀ k : Fin d, |a.c k - b.c k| < a.r + b.r

/-- Boundary-inclusive touching of two axis-aligned hypercubes in `ℝ^d`. -/
def touch {d : ℕ} (a b : Cube d) : Prop :=
  ∀ k : Fin d, |a.c k - b.c k| ≤ a.r + b.r

/-- At most `2 ^ d` pairwise non-overlapping hypercubes of half-side `≥ a.r` can stand
in relation `rel` to `a`. -/
def Bound (d : ℕ) (rel : Cube d → Cube d → Prop) : Prop :=
  ∀ (n : ℕ) (a : Cube d) (s : Fin n → Cube d),
    (∀ i, a.r ≤ (s i).r ∧ rel a (s i)) →
    (∀ i j, i ≠ j → ¬ hit (s i) (s j)) →
    n ≤ 2 ^ d

theorem main :
    (∀ d : ℕ, Bound d hit) ∧
    (∀ d : ℕ, Bound d touch ↔ d = 0) := by
  sorry

end OMA.S_mo_132350_c2
