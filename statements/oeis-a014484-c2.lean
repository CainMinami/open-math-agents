-- corrects: oeis-a014484
import Mathlib

/-!
# OEIS A014484: Expansion of (1 + 2x)/(1 - 2x)^4 (E.g.f.)

Source: https://oeis.org/A014484
Credit: @dreamzzz-dev, @yhay81

The parent statement `oeis-a014484` bypassed the defining exponential generating function
`(1 + 2x) / (1 - 2x)^4` by defining `a(n)` directly via Ralf Stephan's explicit formula
`(n + 2)! * (2n + 3) * 2^n / 6`.

This corrected edition defines `a(n)` directly from the exponential generating function
`egf = (1 + 2X) * (1 - 2X)⁻¹ ^ 4` in `PowerSeries ℚ` as `a(n) = n! * coeff n egf` (offset 0),
and states:
1. Ralf Stephan's explicit formula (Mar 24 2004):
   `a(n) = (n + 1) * (n + 2) * (2n + 3) / 6 * 2^n * n!` for all `n : ℕ`, and
2. R. J. Mathar's three-term recurrence (Jun 11 2013, verified by Robert Israel, Jul 11 2018):
   `a(n) + (-2n - 9) * a(n - 1) + 6 * (n + 1) * a(n - 2) = 0` for all `n ≥ 2`.

Not covered: integrality of `a(n)` as a `ℕ`-valued sequence (immediate from the explicit formula).
-/

namespace OMA.S_oeis_a014484_c2

/-- The defining exponential generating function `(1 + 2X) / (1 - 2X)^4` in `PowerSeries ℚ`. -/
noncomputable def egf : PowerSeries ℚ :=
  (1 + PowerSeries.C 2 * PowerSeries.X) * (1 - PowerSeries.C 2 * PowerSeries.X)⁻¹ ^ 4

/-- `a(n)` (OEIS A014484, offset 0): the `n`-th coefficient of `egf` multiplied by `n!`. -/
noncomputable def a (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n egf

/-- Ralf Stephan's explicit formula and R. J. Mathar's three-term recurrence for A014484. -/
theorem main :
    (∀ n : ℕ, a n = ((n : ℚ) + 1) * ((n : ℚ) + 2) * (2 * (n : ℚ) + 3) / 6 *
      2 ^ n * (n.factorial : ℚ)) ∧
    (∀ n : ℕ, 2 ≤ n →
      a n + (-2 * (n : ℚ) - 9) * a (n - 1) + 6 * ((n : ℚ) + 1) * a (n - 2) = 0) := by
  sorry

end OMA.S_oeis_a014484_c2
