-- corrects: oeis-a255162
import Mathlib

/-!
OEIS A255162, Colin Barker's two conjectures.
https://oeis.org/A255162/a255162_2.pdf

We interpret the repeated figure as similar copies of the initial pair
(side 4, radius 2 + √3), aligned at the bottom. The next circle is the
incircle of the current regular hexagon. Its radius is the apothem:
the triangle from center to side midpoint to vertex has hypotenuse
equal to the side and short leg equal to half the side.
-/
namespace OMA.S_oeis_a255162_c2

def Nested (s r : ℕ → ℝ) : Prop :=
  s 0 = 4 ∧ ∀ n, 0 < s n ∧ 0 < r n ∧
    4 * r n = s n * (2 + Real.sqrt 3) ∧
    r (n + 1) ^ 2 + (s n / 2) ^ 2 = s n ^ 2

theorem main : (∃ s r, Nested s r) ∧
    ∀ s r, Nested s r → ∃ a b : ℕ → ℤ,
      (∀ n (u v : ℤ), r n = (u : ℝ) + v * Real.sqrt 3 ↔ u = a n ∧ v = b n) ∧
      (∀ n, a (n + 2) = -12 * a (n + 1) + 12 * a n) ∧
      PowerSeries.mk (fun n => (a n : ℚ)) * (12 * PowerSeries.X ^ 2 - 12 * PowerSeries.X - 1) =
        -2 * (12 * PowerSeries.X + 1) := by
  sorry

end OMA.S_oeis_a255162_c2
