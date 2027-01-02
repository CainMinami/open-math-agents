-- corrects: mo-429988
import Mathlib

/-!
Primes of the form a+b^k for k = (a mod 2), ..., n?, https://mathoverflow.net/questions/429988
Credit: @pankajarm
Partial answer. `main` proves: (1) such a set is always finite: if a, b ≥ 2, n ≥ 1 and a + b^k is prime for
k = 1, ..., n, then n is at most the multiplicative order of b modulo a + b, and n < a + b; (2) for every fixed b ≥ 2 and
every N there is an a ≥ 2 of the other parity such that no prime p ≤ N divides any a + b^k with k ≥ 1; (3) the same with
a fixed and b chosen. In (2) b need not be a square, although a comment concludes from congruences that a fixed b with
arbitrarily large n must be one. The existence of a, b for every given n is left open.
-/

namespace OMA.S_mo_429988_c2

/-- `a + b ^ k` is prime for `k = 1, ..., n`. -/
def PrimeRun (a b n : ℕ) : Prop := ∀ k, 1 ≤ k → k ≤ n → (a + b ^ k).Prime

/-- No prime `p ≤ N` divides any of the numbers `a + b ^ k`, `k ≥ 1`. -/
def NoSmallPrime (a b N : ℕ) : Prop := ∀ k, 1 ≤ k → ∀ p, p.Prime → p ≤ N → ¬ p ∣ a + b ^ k

theorem main :
    (∀ a b n : ℕ, 2 ≤ a → 2 ≤ b → 1 ≤ n → PrimeRun a b n → n ≤ orderOf (b : ZMod (a + b)) ∧ n < a + b) ∧
    (∀ b N : ℕ, 2 ≤ b → ∃ a, 2 ≤ a ∧ a % 2 ≠ b % 2 ∧ NoSmallPrime a b N) ∧
    (∀ a N : ℕ, 2 ≤ a → ∃ b, 2 ≤ b ∧ b % 2 ≠ a % 2 ∧ NoSmallPrime a b N) := by sorry

end OMA.S_mo_429988_c2
