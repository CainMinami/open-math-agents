-- corrects: oeis-a279014
import Mathlib

/-!
# A279014: a(n) = Sum_{k=0..n} fibonacci(k+1)*binomial(2*n-1,n-k)

Source: https://oeis.org/A279014

This corrected edition defines `a n` genuinely (non-circularly) by the OEIS definition
`a 0 = 1` and `a n = ∑ k ∈ Finset.range (n + 1), Nat.fib (k + 1) * Nat.choose (2 * n - 1) (n - k)`
for `n ≥ 1`, and states both:
1. The generating function recorded in the entry (with denominator cleared over `ℚ`
   using `S = (1 + X)^(1/2)` evaluated at `-4 * X`):
   `PowerSeries.mk (fun n => (a n : ℚ)) * (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3) =
     1 - 6 * X + 7 * X ^ 2 + 4 * X ^ 3 + (1 - 4 * X + X ^ 2) * S`;
2. R. J. Mathar's conjectured order-4 D-finite recurrence (Mar 12 2017) for all `n ≥ 5`.

The parent statement (`oeis-a279014`) defined `a n` circularly as the `n`-th coefficient
of the generating function instead of the Fibonacci-binomial sum defining A279014.

Not covered: asymptotic growth rate of `a n`.

Credit: @vivanpoddar, @yhay81
-/

namespace OMA.S_oeis_a279014_c2

open PowerSeries

/-- A279014: `a 0 = 1`, and for `n ≥ 1`,
`a n = ∑ k = 0..n, fib(k + 1) * binomial(2*n - 1, n - k)`. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else ∑ k ∈ Finset.range (n + 1), Nat.fib (k + 1) * Nat.choose (2 * n - 1) (n - k)

/-- The square root `√(1 - 4X)` with constant term `1`. -/
noncomputable def S : PowerSeries ℚ :=
  (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (-4 * X)

theorem main :
    (PowerSeries.mk (fun n => (a n : ℚ)) * (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3) =
      1 - 6 * X + 7 * X ^ 2 + 4 * X ^ 3 + (1 - 4 * X + X ^ 2) * S) ∧
    (∀ n : ℕ, 5 ≤ n →
      (3 * (n : ℚ) ^ 2 - 62 * (n : ℚ)) * (a n : ℚ)
        + (3 * (n : ℚ) ^ 2 + 362 * (n : ℚ) - 247) * (a (n - 1) : ℚ)
        + (-171 * (n : ℚ) ^ 2 + 220 * (n : ℚ) + 162) * (a (n - 2) : ℚ)
        + (417 * (n : ℚ) ^ 2 - 2570 * (n : ℚ) + 3551) * (a (n - 3) : ℚ)
        + (108 * (n : ℚ) ^ 2 - 614 * (n : ℚ) + 826) * (a (n - 4) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a279014_c2
