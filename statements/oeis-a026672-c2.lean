-- corrects: oeis-a026672
import Mathlib

/-!
# A026672: Mathar's recurrence for T(2n, n-1) of A026736

Source: https://oeis.org/A026672 and https://oeis.org/A026736
Credit: @ivillar, @yhay81

Correction over `oeis-a026672`: the parent statement defined the sequence directly
as the coefficients of Philippe Deléham's closed-form generating function
`x * C(x)^4 / (1 - x * C(x)^3)` instead of the OEIS entry's definition
`T(2n, n-1)` where `T` is the triangular array A026736 (data: 1, 5, 22, 94, 398, ...).

This file defines `T` literally by the recurrence of A026736, defines
`b n = if n = 0 then 0 else T (2 * n) (n - 1)` (so `b 1 = 1, b 2 = 5, b 3 = 22, b 4 = 94, ...`,
matching the indexing of the generating function), and states R. J. Mathar's recurrence
(Aug 08 2015) for `b n`, `n ≥ 3`:
`-(n+1)*(n-6)*b(n) + 2*(4*n^2-23*n+3)*b(n-1) + 3*(-5*n^2+33*n-42)*b(n-2)`
`- 2*(2*n-3)*(n-5)*b(n-3) = 0`.

Not covered: the equivalent definitions via A026670 and A026725 and Philippe Deléham's
generating function are not stated separately.
-/

namespace OMA.S_oeis_a026672_c2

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

/-- A026672 indexed from 1 (`b 0 = 0`, `b n = T (2 * n) (n - 1)` for `n ≥ 1`). -/
def b (n : ℕ) : ℤ :=
  if n = 0 then 0 else T (2 * n) (n - 1)

/-- R. J. Mathar's recurrence for A026672 (in the g.f. indexing `b n`), for `n ≥ 3`. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    (6 + 5 * (n : ℤ) - (n : ℤ) ^ 2) * b n
    + (6 - 46 * (n : ℤ) + 8 * (n : ℤ) ^ 2) * b (n - 1)
    + (-126 + 99 * (n : ℤ) - 15 * (n : ℤ) ^ 2) * b (n - 2)
    + (-30 + 26 * (n : ℤ) - 4 * (n : ℤ) ^ 2) * b (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a026672_c2
