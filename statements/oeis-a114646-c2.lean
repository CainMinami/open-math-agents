-- corrects: oeis-a114646
import Mathlib

/-!
# Trace of the inverse fourth power of the minimum matrix

Source: https://oeis.org/A114646 (Jeffery's conjectures).
As discussed in issue #156627, the recurrence begins at n = 4.
Indeed the generating function has numerator of degree three and the
third term is 117, not 93. We keep the full generating function and
make the exceptional third coefficient explicit. The empty matrix gives
the zero constant coefficient.
-/

namespace OMA.S_oeis_a114646_c2

def M (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => ((min ((i : ℕ) + 1) ((j : ℕ) + 1) : ℕ) : ℚ)

noncomputable def a (n : ℕ) : ℚ := Matrix.trace ((M n)⁻¹ ^ 4)

theorem main : PowerSeries.mk a * (1 - PowerSeries.X) ^ 2 =
      PowerSeries.X * (1 + 45 * PowerSeries.X + 24 * PowerSeries.X ^ 2) ∧
    (a 1 = 1 ∧ a 2 = 47 ∧ a 3 = 117 ∧
      ∀ n : ℕ, 4 ≤ n → a n = 2 * a (n - 1) - a (n - 2)) := by
  sorry

end OMA.S_oeis_a114646_c2
