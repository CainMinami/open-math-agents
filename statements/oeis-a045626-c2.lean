-- corrects: oeis-a045626
import Mathlib

/-!
A045626, https://oeis.org/A045626. Ralf Stephan's generating function conjecture.

We use augmented curvature-center coordinates (b, b|p|² - 1/b, bp)
for an oriented sphere of center p in three-space and signed radius 1/b.
For nonzero b the unit equation below determines the second coordinate
uniquely, with p recovered by dividing the last three coordinates by b.
The pairing of two such vectors is -1 exactly when
|p-q|² = (1/b + 1/c)², including internal contact with the enclosing sphere.
The chain always takes the other sphere touching the four retained spheres.
-/

namespace OMA.S_oeis_a045626_c2

noncomputable def contactForm (u v : Fin 5 → ℝ) : ℝ :=
  u 2 * v 2 + u 3 * v 3 + u 4 * v 4 - (u 0 * v 1 + u 1 * v 0) / 2

theorem main : ∀ (s : ℕ → Fin 5 → ℝ)
    (finiteRadius : ∀ n, s n 0 ≠ 0)
    (unitSphere : ∀ n, contactForm (s n) (s n) = 1)
    (touch : ∀ i j : ℕ, i < j → j ≤ i + 4 → contactForm (s i) (s j) = -1)
    (other : ∀ n, s (n + 5) ≠ s n)
    (h0 : s 0 0 = -1) (h1 : s 1 0 = 2) (h2 : s 2 0 = 3)
    (h3 : s 3 0 = 3) (h4 : s 4 0 = 5),
    PowerSeries.mk (fun n => s n 0) *
      ((1 + PowerSeries.X) * (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 -
        2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4)) =
      -(1 - 3 * PowerSeries.X - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 +
        2 * PowerSeries.X ^ 4) := by sorry

end OMA.S_oeis_a045626_c2
