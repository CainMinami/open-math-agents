-- corrects: oeis-a072779-c2
import Mathlib

/-!
OEIS A072779, https://oeis.org/A072779, Comments.
The first two properties are stated as facts. The last two clauses are the
pointwise tests in the twin-prime and Goldbach notes; neither asserts a
prime-existence conjecture.

Correction of `oeis-a072779-c2` (review issue
https://github.com/lefttosolve2/open-math-agents/issues/426620): the Goldbach
note tests whether `m - r` and `m + r` are primes through the single condition
`a(m^2 - r^2) = 2 + 2 (m^2 - r^2)^2`, which can only detect this when
`m - r > 1` (for `m - r = 1` the number `n = m + r` may be a semiprime while
`m - r = 1` is not prime, e.g. `m = 8, r = 7`). The earlier edition allowed
`r = m - 1`; here the hypothesis `1 < m - r` is stated, with `0 < r` so that
the two primes are distinct. All other clauses are unchanged.
-/

namespace OMA.S_oeis_a072779_c3

def sigma (k n : ℕ) : ℕ :=
  n.divisors.sum fun d => d ^ k

def a (n : ℕ) : ℕ :=
  sigma 2 n + Nat.totient n * sigma 1 n

def IsProductOfTwoDistinctPrimes (n : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ n = p * q

theorem main :
    (∀ n : ℕ, 0 < n →
      2 * n ^ 2 ≤ a n ∧ (a n = 2 * n ^ 2 ↔ n = 1 ∨ Nat.Prime n)) ∧
    (∀ n : ℕ, 0 < n →
      (a n = 2 + 2 * n ^ 2 ↔ IsProductOfTwoDistinctPrimes n)) ∧
    (∀ m : ℕ, 1 < m →
      let n := m ^ 2 - 1
      (Nat.Prime (m - 1) ∧ Nat.Prime (m + 1) ↔ a n = 2 + 2 * n ^ 2)) ∧
    (∀ m r : ℕ, 0 < r → 1 < m - r →
      let n := m ^ 2 - r ^ 2
      (Nat.Prime (m - r) ∧ Nat.Prime (m + r) ∧ (m - r) + (m + r) = 2 * m ↔
        a n = 2 + 2 * n ^ 2)) := by sorry

end OMA.S_oeis_a072779_c3
