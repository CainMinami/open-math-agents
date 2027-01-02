-- corrects: oeis-a131135
import Mathlib

/-!
OEIS A131135, https://oeis.org/A131135
Michel Marcus (2019), following the formal series formulation by @agchua.
We include the coefficient identity with a variable numerator slope and
the exact cancellation factor in the original denominator.
-/
namespace OMA.S_oeis_a131135_c2

noncomputable def F (t : ℚ) : PowerSeries ℚ :=
  (PowerSeries.C t * PowerSeries.X - 1) * (PowerSeries.X - 1)⁻¹

noncomputable def a (n : ℕ) : ℕ :=
  (PowerSeries.coeff n (PowerSeries.logOf (F (1 / 2)))).den

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∀ t : ℚ, PowerSeries.coeff n (PowerSeries.logOf (F t)) = (1 - t ^ n) / n) ∧
    a n = ((1 - 1 / 2 ^ n : ℚ) / n).den ∧
    a n = (2 ^ n * n) / Nat.gcd (2 ^ n - 1) n := by sorry

end OMA.S_oeis_a131135_c2
