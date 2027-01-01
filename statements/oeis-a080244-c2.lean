-- corrects: oeis-a080244
import Mathlib

/-!
# A080244: Signed generalized Fibonacci numbers.

Source: https://oeis.org/A080244

The sequence (offset 1) begins 1, -2, 7, -26, 107, -468, 2141, -10124, ...
It is defined by the generating function of the entry (C. Ronaldo, Dec 19 2004),
x*(-1-x+2*x^2+sqrt(1+6*x+x^2))/(2*x*(1+x+x^2-x^3)): the entry's a(n) is the coefficient of x^n.
The square root is the power series with constant term 1, written as (1 + X)^(1/2) evaluated at the
radicand minus 1.

Conjecture (R. J. Mathar, Nov 24 2012):
(n+1)*a(n) +(7*n-2)*a(n-1) +4*(2*n-1)*a(n-2) +6*(n-1)*a(n-3) +(-5*n+1)*a(n-4) +(-n+2)*a(n-5)=0.

What was corrected (review issue #293097, following #191100): the previous edition `oeis-a080244`
paired the recurrence with the offset-1 terms, where it fails at n = 6 (left-hand side 124); the
entry's history shows the generating function was adapted to offset 1 (V. Librandi, Aug 05 2013)
after Mathar stated the recurrence, which holds for the sequence read with offset 0, i.e. with
a(n) the coefficient of x^(n+1). Here `a n` is `coeff (n + 1)` of the same series and the
recurrence, unchanged, is stated for all n >= 5 (the first n at which a(n-5) is a term).
-/

namespace OMA.S_oeis_a080244_c2

open PowerSeries

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 + 6 * X + X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- A080244 read with offset 0: `a n` is the coefficient of x^(n+1) in the generating function of
the entry, i.e. the entry's term a(n+1), so a 0 = 1, a 1 = -2, a 2 = 7. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff (n + 1)
    ((-1 - X + 2 * X ^ 2 + S)
      * (2 + 2 * X + 2 * X ^ 2 - 2 * X ^ 3 : PowerSeries ℚ)⁻¹)

/-- Mathar's conjectured recurrence for A080244, for the sequence read with offset 0. -/
theorem main : ∀ n : ℕ, 5 ≤ n →
    ((n : ℚ) + 1) * a n + (7 * (n : ℚ) - 2) * a (n - 1) + 4 * (2 * (n : ℚ) - 1) * a (n - 2)
      + 6 * ((n : ℚ) - 1) * a (n - 3) + (-5 * (n : ℚ) + 1) * a (n - 4)
      + (-(n : ℚ) + 2) * a (n - 5) = 0 := by
  sorry

end OMA.S_oeis_a080244_c2
