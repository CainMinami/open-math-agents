-- corrects: oeis-a126568
import Mathlib

/-!
# A126568: Mathar's recurrence from the binomial transform of A026641

Source: https://oeis.org/A126568
Credit: @vivanpoddar, @yhay81

OEIS A126568 (Philippe Deléham, Mar 13 2007; offset 0) is the binomial transform of OEIS A026641,
where `A026641(n) = ∑_{k=0}^{n} (-1)^(n - k) * C(n + k, k)`.
Data: `1, 2, 7, 29, 127, 572, 2623, 12182, 57115, ...`.

Conjecture (R. J. Mathar, Jun 30 2013):
`4*n*a(n) + 2*(2*n - 7)*a(n - 1) + (-163*n + 267)*a(n - 2) + 10*(23*n - 58)*a(n - 3) + 75*(-n + 3)*a(n - 4) = 0`.

Why this corrects `oeis-a126568`: the parent statement defined `a(n)` via Vladimir Kruchinin's
closed-form generating function `(1 - 5*x + 3*sqrt(1 - 6*x + 5*x^2)) / (4 - 22*x + 10*x^2)`
rather than as the binomial transform of A026641. Here `a(n)` is defined directly as
`∑_{k=0}^{n} C(n, k) * b(k)` where `b(k) = ∑_{j=0}^{k} (-1)^(k - j) * C(k + j, j)` is A026641(k).

`main` states Mathar's recurrence for all `n ≥ 4`.

Not covered: the Hankel transform `3^n`, row sums of A110877, and Vaclav Kotesovec's asymptotic formula.
-/

namespace OMA.S_oeis_a126568_c2

/-- OEIS A026641(k): `∑_{j=0}^{k} (-1)^(k - j) * C(k + j, j)`. -/
def b (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * ((k + j).choose j : ℤ)

/-- OEIS A126568(n): binomial transform of A026641, `∑_{k=0}^{n} C(n, k) * b(k)`. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * b k

/-- Mathar's recurrence for OEIS A126568 (`n ≥ 4`). -/
theorem main :
    ∀ n : ℕ, 4 ≤ n →
      4 * (n : ℤ) * a n + 2 * (2 * (n : ℤ) - 7) * a (n - 1) +
        (-163 * (n : ℤ) + 267) * a (n - 2) + 10 * (23 * (n : ℤ) - 58) * a (n - 3) +
        75 * (-(n : ℤ) + 3) * a (n - 4) = 0 := by
  sorry

end OMA.S_oeis_a126568_c2
