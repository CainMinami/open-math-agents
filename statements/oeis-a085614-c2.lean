-- corrects: oeis-a085614
import Mathlib

/-!
# Mathar's recurrence for elementary arches
https://oeis.org/A085614 gives the ordinary generating function by
series reversion. Its coefficient of X is a(1), and the recurrence
uses only indices in the entry's range starting at 1.
-/
namespace OMA.S_oeis_a085614_c2
open PowerSeries
noncomputable section

def cubic : PowerSeries ℚ := X - C 3 * X ^ 2 + C 2 * X ^ 3

def arches : PowerSeries ℚ :=
  cubic.substInvOfIsUnit (by
    simp [cubic, coeff_C_mul, coeff_X_pow, coeff_X])

def a (n : ℕ) : ℚ := coeff n arches

theorem main : ∀ n : ℕ, 4 ≤ n →
    (n : ℚ) * (n - 1 : ℚ) * a n + (n - 1 : ℚ) * (n - 2 : ℚ) * a (n - 1)
      - 12 * (3 * (n : ℚ) - 5) * (3 * (n : ℚ) - 7) * a (n - 2)
      - 12 * (3 * (n : ℚ) - 8) * (3 * (n : ℚ) - 10) * a (n - 3) = 0 := by
  sorry

end
end OMA.S_oeis_a085614_c2
