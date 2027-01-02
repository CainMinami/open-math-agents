-- corrects: oeis-a338861
import Mathlib

/-!
OEIS A338861, https://oeis.org/A338861

The two lower bounds recorded by Hugo Pfoertner after the first 19 terms.
The maximum ranges over all primitive dissections, without any assumption
of minimality, distinct side lengths or coprime rectangle dimensions.
-/

namespace OMA.S_oeis_a338861_c2

/-- Indicator of a unit cell in a half-open interval of length `s` starting at `a`. -/
def hit (a s k : ℕ) : ℤ := if a ≤ k ∧ k < a + s then 1 else 0

/-- Possible rectangle areas for exactly `n` squares. The coordinates `x i`, `y i`
give the lower left corner of square `i`. Equality of coverage multiplicities
at every unit cell requires a disjoint tiling with no gaps and no protrusions.
Integer side lengths give a unit grid by following horizontal and vertical
slices from the sides of the rectangle. -/
def areas (n : ℕ) : Set ℕ :=
  {A | ∃ (w h : ℕ) (s x y : Fin n → ℕ),
    0 < w ∧ 0 < h ∧ A = w * h ∧ (∀ i, 0 < s i) ∧ Finset.univ.gcd s = 1 ∧
    ∀ u v : ℕ, (∑ i, hit (x i) (s i) u * hit (y i) (s i) v) =
      hit 0 w u * hit 0 h v}

/-- The maxima a(20) and a(21) exist and satisfy the two published lower bounds. -/
theorem main :
    (∃ a, IsGreatest (areas 20) a ∧ 876696755 ≤ a) ∧
    (∃ a, IsGreatest (areas 21) a ∧ 2735106696 ≤ a) := by
  sorry

end OMA.S_oeis_a338861_c2
