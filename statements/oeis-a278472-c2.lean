-- corrects: oeis-a278472
import Mathlib

/-!
# A278472: Mathar's recurrence from the defining Fibonacci-binomial sum

Source: https://oeis.org/A278472
Credit: @vivanpoddar, @yhay81

The parent formalization `oeis-a278472` defined `a(n)` directly as the coefficients of the
algebraic generating function listed in the OEIS Formula section rather than from the entry's
actual defining formula `a(n) = Sum_{i=0..n} Fibonacci(i+1) * binomial(2*n - i + 2, n + 2)`.

This statement defines `a(n)` directly by that Fibonacci-binomial sum (with `Nat.fib` and
`Nat.choose`) and states R. J. Mathar's conjectured recurrence (Mar 06 2017) for all `n ≥ 3`:
`(n+2)*(n^2-4*n+1)*a(n) + 2*(-4*n^3+9*n^2+16*n-6)*a(n-1)
  + (15*n^3-38*n^2-9*n+14)*a(n-2) + 2*(2*n-1)*(n^2-2*n-2)*a(n-3) = 0`.

Not covered: separate OEIS comments or alternative representations not part of Mathar's
conjecture.
-/

namespace OMA.S_oeis_a278472_c2

/-- A278472(n) (offset 0): `∑_{i=0}^n Fibonacci(i+1) * binomial(2*n - i + 2, n + 2)`. -/
def a (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (n + 1), (Nat.fib (i + 1) : ℚ) * ((2 * n - i + 2).choose (n + 2) : ℚ)

/-- R. J. Mathar's conjectured recurrence for A278472 (for `n ≥ 3`). -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    ((n : ℚ) ^ 3 - 2 * (n : ℚ) ^ 2 - 7 * (n : ℚ) + 2) * a n
      + (-8 * (n : ℚ) ^ 3 + 18 * (n : ℚ) ^ 2 + 32 * (n : ℚ) - 12) * a (n - 1)
      + (15 * (n : ℚ) ^ 3 - 38 * (n : ℚ) ^ 2 - 9 * (n : ℚ) + 14) * a (n - 2)
      + (4 * (n : ℚ) ^ 3 - 10 * (n : ℚ) ^ 2 - 4 * (n : ℚ) + 4) * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a278472_c2
