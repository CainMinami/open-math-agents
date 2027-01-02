-- corrects: oeis-a227081
import Mathlib

/-!
# A227081: Mathar's recurrence from the row sums of A124576

Source: https://oeis.org/A227081 (and https://oeis.org/A124576)
Credit: @vivanpoddar, @yhay81

OEIS A227081 (R. J. Mathar, Jun 30 2013; offset 0) is the row-sum sequence of triangle
A124576, defined by `T(0, 0) = 1`, `T(0, k) = 0` for `k > 0`, `T(n + 1, 0) = T(n, 0) + T(n, 1)`,
and `T(n + 1, k + 1) = T(n, k) + 4 * T(n, k + 1) + T(n, k + 2)`, with `a(n) = ∑_{k=0}^{n} T(n, k)`.
Data: `1, 2, 8, 40, 212, 1152, 6360, 35520, 200132, ...`.

Conjecture (R. J. Mathar, Jun 30 2013):
`3*n*a(n) + 2*(-13*n + 9)*a(n - 1) + 4*(13*n - 21)*a(n - 2) + 24*(-n + 2)*a(n - 3) = 0`.

Why this corrects `oeis-a227081`: the parent statement defined `a(n)` via Vaclav Kotesovec's
closed-form generating function `1 / (6*x - 1 + 2*sqrt((2*x - 1)*(6*x - 1)))` rather than
as the row sums of A124576. Here `T(n, k)` is defined directly by the A124576 recurrence
from the entry's Maple program, and `a(n) = ∑_{k=0}^{n} T(n, k)`.

`main` states Mathar's recurrence for all `n ≥ 3`.

Not covered: Vaclav Kotesovec's asymptotic formula and the colored Motzkin path interpretation.
-/

namespace OMA.S_oeis_a227081_c2

/-- Triangle `T(n, k)` of OEIS A124576 (`AA(n, k, 1, 4)` in A227081). -/
def T : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => T n 0 + T n 1
  | n + 1, k + 1 => T n k + 4 * T n (k + 1) + T n (k + 2)

/-- OEIS A227081(n): `n`-th row sum `∑_{k=0}^{n} T(n, k)` of A124576. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), T n k

/-- Mathar's recurrence for OEIS A227081 (`n ≥ 3`). -/
theorem main :
    ∀ n : ℕ, 3 ≤ n →
      3 * (n : ℤ) * (a n : ℤ) + 2 * (-13 * (n : ℤ) + 9) * (a (n - 1) : ℤ) +
        4 * (13 * (n : ℤ) - 21) * (a (n - 2) : ℤ) +
        24 * (-(n : ℤ) + 2) * (a (n - 3) : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a227081_c2
