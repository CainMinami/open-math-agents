-- corrects: oeis-a240087
import Mathlib

/-!
# A240087: Smallest difference to start a prime arithmetic progression of three or more terms with the n-th prime number.

Source: https://oeis.org/A240087
Credit: @JeremyDevs

The question: is there, for every odd prime `p`, an integer `d > 0` such that `p`, `p + d` and
`p + 2 d` are all prime?

What changed: the original statement also required that `p - d` is not prime, so that `p` is the
first term of the progression. The page does not ask for this condition, which makes the claim
stronger.

Conventions: prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed,
prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The odd primes are the prime(n) with n >= 2.
-/

namespace OMA.S_oeis_a240087_c2

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- Every odd prime starts a progression of three primes. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ d : ℕ, 0 < d ∧ (pr n + d).Prime ∧ (pr n + 2 * d).Prime := by
  sorry

end OMA.S_oeis_a240087_c2
