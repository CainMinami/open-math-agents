-- corrects: oeis-a106271
import Mathlib

/-!
# A106271: Row sums of number triangle A106270 and Mathar's recurrence

Source: https://oeis.org/A106271 (and https://oeis.org/A106270)
Credit: @ivillar, @yhay81

OEIS A106271 (offset 0) is defined as the row sums of the number triangle
A106270, whose entries for `0 ≤ k ≤ n` are `T(n, k) = 2 * 0^(n - k) - C(n - k)`
(where `C(m)` is the `m`-th Catalan number `catalan m`).

The parent statement `oeis-a106271` bypassed the triangle A106270 and its row
sums entirely, stating Mathar's recurrence only for any formal power series `G`
satisfying `G * (1 - X) = c * S` as an assumed hypothesis.

This corrected edition defines the triangle `T` of A106270 and its row sums
`a n = ∑ k ∈ Finset.range (n + 1), T n k` directly, and `main` states:
1. R. J. Mathar's conjectured recurrence (Nov 09 2012):
   `(n + 1) * a(n) + (1 - 5*n) * a(n - 1) + 2*(2*n - 1) * a(n - 2) = 0` for all `n ≥ 2`.
2. The generating function identity `(∑ a(n) X^n) * (1 - X) = 2 - ∑ C(n) X^n`
   over `ℚ⟦X⟧`.

Not covered: the asymptotic estimate `a(n) ~ -2^(2n+2) / (3*sqrt(π)*n^(3/2))`
(Vaclav Kotesovec, Jul 22 2019).
-/

namespace OMA.S_oeis_a106271_c2

open PowerSeries

/-- Number triangle A106270: `T(n, k) = 2 * 0^(n - k) - C(n - k)` for `k ≤ n`, `0` otherwise. -/
def T (n k : ℕ) : ℤ :=
  if k ≤ n then (if n = k then 2 else 0) - (catalan (n - k) : ℤ) else 0

/-- OEIS A106271 (offset 0): row sums of number triangle A106270. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), T n k

theorem main :
    (∀ n : ℕ, 2 ≤ n →
      ((n : ℤ) + 1) * a n + (1 - 5 * (n : ℤ)) * a (n - 1) +
        2 * (2 * (n : ℤ) - 1) * a (n - 2) = 0) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * (1 - X) =
      2 - PowerSeries.mk (fun n => (catalan n : ℚ))) := by
  sorry

end OMA.S_oeis_a106271_c2
