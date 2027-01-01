-- corrects: mse-1542692

import Mathlib

/-!
# Packing the first 10,000 harmonic rectangles into the unit square

Original source: https://math.stackexchange.com/questions/1542692
Linked family: https://mathoverflow.net/questions/34145/can-we-cover-the-unit-square-by-these-rectangles

The original flagged statement `mse-1542692` only verified the elementary telescoping
sum `∑_{k=1}^n 1 / (k (k + 1)) = 1 - 1 / (n + 1)` and its limit `1`, instead of
formalizing the actual question of placing the first `10,000` rectangles of dimensions
`1/k × 1/(k + 1)` (`k = 1, ..., 10000`) inside the unit square `[0, 1]²` without
overlapping interiors.

This corrected edition `mse-1542692-c2` formalizes the existence of a valid
axis-aligned packing (allowing 90-degree rotations) of the first `10,000` rectangles
into `[0, 1]²` with pairwise disjoint open interiors.
-/

namespace OMA.S_mse_1542692_c2

/-- An axis-aligned rectangle `[x, x + w] × [y, y + h]` in `ℝ²`. -/
structure Rect where
  x : ℝ
  y : ℝ
  w : ℝ
  h : ℝ

/-- The open interior `(x, x + w) × (y, y + h)` of a rectangle. -/
def Rect.interior (r : Rect) : Set (ℝ × ℝ) :=
  Set.Ioo r.x (r.x + r.w) ×ˢ Set.Ioo r.y (r.y + r.h)

/-- A rectangle lies inside the unit square `[0, 1]²`. -/
def Rect.inUnitSquare (r : Rect) : Prop :=
  0 ≤ r.x ∧ 0 ≤ r.y ∧ r.x + r.w ≤ 1 ∧ r.y + r.h ≤ 1

/-- A rectangle has side lengths `1 / (i + 1)` and `1 / (i + 2)` in either orientation. -/
def Rect.hasHarmonicDims (r : Rect) (i : ℕ) : Prop :=
  (r.w = 1 / ((i : ℝ) + 1) ∧ r.h = 1 / ((i : ℝ) + 2)) ∨
  (r.w = 1 / ((i : ℝ) + 2) ∧ r.h = 1 / ((i : ℝ) + 1))

theorem main :
    ∃ f : Fin 10000 → Rect,
      (∀ i : Fin 10000, (f i).hasHarmonicDims i.1) ∧
      (∀ i : Fin 10000, (f i).inUnitSquare) ∧
      Pairwise (fun i j : Fin 10000 => Disjoint (f i).interior (f j).interior) := by
  sorry

end OMA.S_mse_1542692_c2
