-- corrects: oeis-a268543
import Mathlib

/-!
# A268543: Mathar's recurrence for the diagonal of 1/(1 - (y + z + x*z + x*w + x*y*w))

Source: https://oeis.org/A268543
Credit: @ivillar, @yhay81

Correction over `oeis-a268543`: the parent statement defined the sequence directly
via Peter Bala's binomial sum `C(2n, n) * ∑_{k=0}^n C(n, k) * C(2n + k, k)` instead of
the OEIS entry's definition as the diagonal `[x^n y^n z^n w^n]` of the rational power series
`1 / (1 - (y + z + x*z + x*w + x*y*w))` (offset 0; data: 1, 8, 156, 3800, 102340, ...).

This file defines `P : MvPowerSeries (Fin 4) ℚ` as `y + z + x*z + x*w + x*y*w` (with
variables `0 = x, 1 = y, 2 = z, 3 = w`), defines `a n` as the diagonal coefficient
`[x^n y^n z^n w^n] (1 - P)⁻¹`, and states R. J. Mathar's recurrence (Mar 11 2016)
for all `n ≥ 2`:
`2*n^2*(17*n-23)*a(n) + (-1207*n^3+2840*n^2-1897*n+360)*a(n-1) + 4*(17*n-6)*(2*n-3)^2*a(n-2) = 0`.

Not covered: Peter Bala's binomial sum formula is proved as an internal lemma rather than
stated separately in `main`.
-/

namespace OMA.S_oeis_a268543_c2

open MvPowerSeries

/-- The polynomial `y + z + x*z + x*w + x*y*w` in `MvPowerSeries (Fin 4) ℚ`
(`0 = x`, `1 = y`, `2 = z`, `3 = w`). -/
noncomputable def P : MvPowerSeries (Fin 4) ℚ :=
  X 1 + X 2 + X 0 * X 2 + X 0 * X 3 + X 0 * X 1 * X 3

/-- A268543(n): the diagonal coefficient `[x^n y^n z^n w^n]` of `1 / (1 - P)`. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => n)) (1 - P)⁻¹

/-- R. J. Mathar's recurrence for A268543, for `n ≥ 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    2 * (n : ℚ) ^ 2 * (17 * (n : ℚ) - 23) * a n +
      (-1207 * (n : ℚ) ^ 3 + 2840 * (n : ℚ) ^ 2 - 1897 * (n : ℚ) + 360) * a (n - 1) +
      4 * (17 * (n : ℚ) - 6) * (2 * (n : ℚ) - 3) ^ 2 * a (n - 2) = 0 := by
  sorry

end OMA.S_oeis_a268543_c2
