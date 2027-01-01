-- corrects: oeis-a301708
import Mathlib

/-!
# A301708: Coordination sequence for node of type V1 in "krc" 2-D tiling (or net), corrected

Source: https://oeis.org/A301708

Conjecture (Colin Barker, Apr 07 2018), in the formula section of A301708:
a(n) = (i*((-i)^n - i^n) + 22*n) / 4 where i=sqrt(-1).

Correction. `oeis-a301708` states the closed form for every `n ≥ 0`, where it fails at `n = 0`
only: `a(0) = 1` and the right side is `0`. The entry gives no range for it, while its other
closed formulas are given "for n>0". It is stated here for every `n > 0`.

As in `oeis-a301708`, `a(n)` is the coefficient of `x^n` of the g.f. of the entry,
(x^4+4*x^3+x^2+4*x+1)/((x^2+1)*(x-1)^2), which the entry records as confirmed by the work of
Shutov and Maleev (comment of Ray Chandler, Aug 30 2023). The tiling itself is not formalized.
-/

namespace OMA.S_oeis_a301708_c2

open PowerSeries

/-- A301708(n): the coefficient of x^n of (x^4+4x^3+x^2+4x+1)/((x^2+1)(x-1)^2). -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n ((X ^ 4 + 4 * X ^ 3 + X ^ 2 + 4 * X + 1 : PowerSeries ℚ) *
    ((X ^ 2 + 1) * (X - 1) ^ 2)⁻¹)

/-- Barker's closed form, for every `n > 0`. -/
theorem main : ∀ n : ℕ, 0 < n →
    ((a n : ℚ) : ℂ) = (Complex.I * ((-Complex.I) ^ n - Complex.I ^ n) + 22 * (n : ℂ)) / 4 := by
  sorry

end OMA.S_oeis_a301708_c2
