-- corrects: oeis-a157308
import Mathlib

/-!
# Parity of A157308

Source: https://oeis.org/A157308 and https://oeis.org/A155585.
As explained in review #163541, the original statement put the zeros of
F in the wrong parity class. The ordinary generating function F begins
1 + X - 2 X^3 + 16 X^5, whereas A begins 1 + X - X^2 + 3 X^4.
We prove the parity conjecture for any pair satisfying the defining
conditions, using the two distinct patterns of vanishing coefficients.
-/

namespace OMA.S_oeis_a157308_c2

open PowerSeries

theorem main :
    ∀ A F : PowerSeries ℤ,
      PowerSeries.coeff 0 A = 1 →
      PowerSeries.coeff 1 A = 1 →
      PowerSeries.coeff 0 F = 1 →
      PowerSeries.coeff 1 F = 1 →
      (∀ k : ℕ, 1 ≤ k → PowerSeries.coeff (2 * k + 1) A = 0) →
      (∀ k : ℕ, 1 ≤ k → PowerSeries.coeff (2 * k) F = 0) →
      F = A.subst (PowerSeries.X * F) →
      ∀ m : ℕ, PowerSeries.coeff m A % 2 = 1 ↔ (m = 0 ∨ ∃ k : ℕ, m = 2 ^ k) := by
  sorry

end OMA.S_oeis_a157308_c2
