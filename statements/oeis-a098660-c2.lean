-- corrects: oeis-a098660
import Mathlib

/-!
# OEIS A098660: the three-term-shape recurrence with the coefficients 1, 4, -8, -32

Source: https://oeis.org/A098660 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition
(formalization by @ivillar).

A098660 (offset 0): "E.g.f. BesselI(0,2*sqrt(2)*x) + BesselI(1,2*sqrt(2)*x)/sqrt(2)."
Data: 1, 1, 4, 6, 24, 40, 160, 280, 1120, ...
Formula section: "G.f.: 1/sqrt(1-8*x^2)+(1-sqrt(1-8*x^2))/(4*x*sqrt(1-8*x^2)) =
(1+4*x-sqrt(1-8*x^2))/(4*x*sqrt(1-8*x^2))." and "a(n) = binomial(n, floor(n/2))2^floor(n/2)."
Conjecture line (R. J. Mathar, Nov 15 2011):
"Conjecture: (n+1)*a(n) + (n-1)*a(n-1) - n*a(n-2) + (2-n)*a(n-3) = 0."

Formalization notes (as in the former edition). The generating function is the definition:
a(n) is the coefficient of x^n of that series, where the square root is the power series with
constant term 1 (the binomial series (1 + X)^(1/2) evaluated at the radicand minus 1), with
R = 1 - 8*X^2 the radicand. Multiplying numerator and denominator by sqrt(1 - 8x^2) gives the
form used below; the division by x is the shift of the index by 1.

What changed. The printed coefficients are wrong already on the data: at n = 3 the left side
is 4*6 + 2*4 - 3*1 - 1*1 = 28, not 0. The recurrence of the same shape that the sequence
satisfies is (n+1)*a(n) + 4*(n-1)*a(n-1) - 8*n*a(n-2) - 32*(n-2)*a(n-3) = 0, the form named by
the project's review of the former edition. This edition states it for every n >= 3 (it
involves a(n-3) and the offset is 0). Nothing else changes.
Check at n = 3: 4*6 + 4*2*4 - 8*3*1 - 32*1*1 = 0; at n = 4: 5*24 + 4*3*6 - 8*4*4 - 32*2*1 = 0.
-/

namespace OMA.S_oeis_a098660_c2

open PowerSeries

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 8 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- A098660: the coefficient of x^n in the generating function of the entry. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff (n + 1)
    ((-1 + 8 * X ^ 2 + (1 + 4 * X) * S)
      * (4 - 32 * X ^ 2 : PowerSeries ℚ)⁻¹)

/-- The recurrence of the same shape with the coefficients 1, 4, -8, -32. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    ((n : ℚ) + 1) * a n + 4 * ((n : ℚ) - 1) * a (n - 1) + (-8 * (n : ℚ)) * a (n - 2)
      + (-32 * ((n : ℚ) - 2)) * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a098660_c2
