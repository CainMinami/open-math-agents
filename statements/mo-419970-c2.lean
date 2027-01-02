-- corrects: mo-419970
import Mathlib

/-!
Primes in arithmetic progressions: weak version of Linnik's theorem with prime power modulus?,
https://mathoverflow.net/questions/419970
Credit: @pankajarm
For every modulus k ≥ 2, proved: every prime q ≡ 1 (mod k) satisfies q ≥ k + 1, and q ≥ 2k + 1 when k is an odd
prime power p^j; and some prime q ≡ 1 (mod k) satisfies q ≤ (k + 1)^φ(k) (the least prime factor of the cyclotomic
value Φ_k(k)). For k = p^j every such q has log q / (j log p) > 1, so the lower bound K(p) ≥ 1 reached in the
answer holds for the elementary reason q > p^j.
This is a partial answer: the upper bound here is only exponential, and bounds for K(p) better than those known for
L(p) are not covered.
-/

namespace OMA.S_mo_419970_c2

theorem main :
    (∀ k : ℕ, 2 ≤ k →
      (∀ q : ℕ, q.Prime → q ≡ 1 [MOD k] → k + 1 ≤ q) ∧
      (∃ q : ℕ, q.Prime ∧ q ≡ 1 [MOD k] ∧ q ≤ (k + 1) ^ Nat.totient k)) ∧
    (∀ p j : ℕ, p.Prime → p ≠ 2 → 1 ≤ j →
      ∀ q : ℕ, q.Prime → q ≡ 1 [MOD p ^ j] → 2 * p ^ j + 1 ≤ q) ∧
    (∀ p j : ℕ, p.Prime → 1 ≤ j →
      ∀ q : ℕ, q.Prime → q ≡ 1 [MOD p ^ j] → 1 < Real.log q / (j * Real.log p)) := by
  sorry

end OMA.S_mo_419970_c2
