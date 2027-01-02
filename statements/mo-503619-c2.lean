-- corrects: mo-503619
import Mathlib

/-!
A provable version of alternative to Sophie Germain Primes, https://mathoverflow.net/questions/503619
Credit: @pankajarm

Background result: why the exponent α in the question must be below 1. `main` proves, for every n ≥ 1, that 2n + 1 has a
prime factor q ≥ n iff 2n + 1 is prime, and that when 2n + 1 is composite every prime factor q of it has 3q ≤ 2n + 1.
So the case α = 1 of the first statement (largest prime factor of 2p + 1 at least p) is exactly the open Sophie Germain
conjecture. The best known α < 1 and the frequency claims are not covered.
-/

namespace OMA.S_mo_503619_c2

theorem main : ∀ n : ℕ, 1 ≤ n →
    ((∃ q : ℕ, q.Prime ∧ q ∣ 2 * n + 1 ∧ n ≤ q) ↔ (2 * n + 1).Prime) ∧
    (¬ (2 * n + 1).Prime → ∀ q : ℕ, q.Prime → q ∣ 2 * n + 1 → 3 * q ≤ 2 * n + 1) := by sorry

end OMA.S_mo_503619_c2
