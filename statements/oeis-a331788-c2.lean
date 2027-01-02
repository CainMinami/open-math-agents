-- corrects: oeis-a331788
import Mathlib

/-!
# A331788: Smallest m such that every m consecutive integers contain one with digit sum divisible by n

Source: https://oeis.org/A331788
Credit: @ivillar, @yhay81

OEIS A331788 (offset 1, Jianing Song, Jan 25 2020) defines `a(n)` as the
smallest `m` such that for any `N`, at least one of `S(N), S(N+1), ..., S(N+m-1)`
is divisible by `n`, where `S(N)` is the base-10 sum of digits of `N`.

The parent statement `oeis-a331788` bypassed the digit-sum definition and
defined `a(n)` circularly by the closed-form formula
`10^s * (2*t - gcd(t, 9) + 1) - 1` (for `n = 9*s + t`, `1 ≤ t ≤ 9`), reducing
Colin Barker's generating function and recurrence to a 16-line algebraic check.

This corrected edition defines `a(n)` directly from the base-10 digit-sum
property (`sInf {m | ∀ N, ∃ k, N ≤ k ∧ k < N + m ∧ n ∣ (Nat.digits 10 k).sum}`),
and `main` states:
1. The closed-form formula `a(n) = 10^s * (2*t - gcd(t, 9) + 1) - 1` for all `n ≥ 1`.
2. Colin Barker's generating function identity (Jan 26 2020) over `ℤ⟦X⟧`.
3. Colin Barker's linear recurrence `a(n) = a(n-1) + 10*a(n-9) - 10*a(n-10)` for `n ≥ 11`.

Not covered: the general base-`b` analogue (OEIS A331787).
-/

namespace OMA.S_oeis_a331788_c2

open PowerSeries

/-- Base-10 sum of digits of `k`. -/
def digitSum (k : ℕ) : ℕ :=
  (Nat.digits 10 k).sum

/-- OEIS A331788 (offset 1): smallest `m` such that every `m` consecutive natural
numbers contain one whose base-10 digit sum is divisible by `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ k < N + m ∧ n ∣ digitSum k}

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      a n = 10 ^ ((n - 1) / 9) *
        (2 * ((n - 1) % 9 + 1) - Nat.gcd ((n - 1) % 9 + 1) 9 + 1) - 1) ∧
    (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - X) * (1 - 10 * X ^ 9)) =
      X * (1 + 2 * X + 4 * X ^ 3 + 2 * X ^ 4 + 4 * X ^ 6 + 2 * X ^ 7 - 6 * X ^ 8)) ∧
    (∀ n : ℕ, 11 ≤ n →
      (a n : ℤ) = (a (n - 1) : ℤ) + 10 * (a (n - 9) : ℤ) - 10 * (a (n - 10) : ℤ)) := by
  sorry

end OMA.S_oeis_a331788_c2
