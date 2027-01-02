-- corrects: oeis-a026743
import Mathlib

/-!
# A026743: Mathar's recurrence for row sums of A026736

Source: https://oeis.org/A026743 and https://oeis.org/A026736
Credit: @ivillar, @yhay81

Correction over `oeis-a026743`: the parent statement defined `a(n)` directly as the
coefficients of David Callan's closed-form generating function
`((1-3*x^2)*sqrt((1+2*x)/(1-2*x)) + (1+2*x)*(1+x^2)) / (2*(1 - 4*x^2 - x^4))`
instead of the OEIS entry's definition `a(n) = Sum_{j=0..n} T(n, j)` where `T` is the
triangular array A026736 (offset 0: 1, 2, 4, 8, 17, 34, 73, 146, 314, ...).

This file defines `T n k` literally by the recurrence of A026736:
`T(n, 0) = T(n, n) = 1`, and for `n ≥ 2` and `1 ≤ k ≤ n - 1`,
`T(n, k) = T(n - 1, k - 1) + T(n - 2, k - 1) + T(n - 1, k)` if `n` is even and
`k = (n - 2) / 2`, else `T(n, k) = T(n - 1, k - 1) + T(n - 1, k)`.
It sets `a n = ∑ j ∈ Finset.range (n + 1), T n j` and states R. J. Mathar's
conjectured recurrence (Jan 13 2023):
`n*a(n) - 2*a(n-1) + (-11*n+20)*a(n-2) + 14*a(n-3) + (39*n-152)*a(n-4) - 22*a(n-5)`
`+ (-41*n+268)*a(n-6) - 6*a(n-7) + 12*(-n+6)*a(n-8) = 0` for all `n ≥ 8`.

Not covered: David Callan's generating function is not stated as a separate conjunct.
-/

namespace OMA.S_oeis_a026743_c2

/-- The triangular array A026736 (0 outside `0 ≤ k ≤ n`). -/
def T : ℕ → ℕ → ℤ
  | n, k =>
    if k = 0 ∨ k = n then 1
    else if n < k then 0
    else if n % 2 = 0 ∧ 2 * k + 2 = n then
      T (n - 1) (k - 1) + T (n - 2) (k - 1) + T (n - 1) k
    else
      T (n - 1) (k - 1) + T (n - 1) k
termination_by n _ => n
decreasing_by all_goals omega

/-- A026743(n): row sum `∑_{j=0}^n T(n, j)` of A026736. -/
def a (n : ℕ) : ℤ := ∑ j ∈ Finset.range (n + 1), T n j

/-- R. J. Mathar's conjectured recurrence for A026743, for `n ≥ 8`. -/
theorem main : ∀ n : ℕ, 8 ≤ n →
    (n : ℤ) * a n - 2 * a (n - 1) + (-11 * (n : ℤ) + 20) * a (n - 2)
    + 14 * a (n - 3) + (39 * (n : ℤ) - 152) * a (n - 4) - 22 * a (n - 5)
    + (-41 * (n : ℤ) + 268) * a (n - 6) - 6 * a (n - 7)
    + 12 * (-(n : ℤ) + 6) * a (n - 8) = 0 := by
  sorry

end OMA.S_oeis_a026743_c2
