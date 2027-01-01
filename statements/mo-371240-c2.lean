-- corrects: mo-371240
import Mathlib

/-!
# Which sums of two squares are totients?

MathOverflow 371240. This gives a finite membership test for the intersection.
For positive n the candidate primes are among d + 1 for divisors d of n.
A selected prime p contributes p - 1 once, and only selected primes may
occur in the remaining quotient. The parity test applies to n as a whole,
so odd valuations from different contributions can cancel in pairs.
The zero case uses Mathlib's convention φ(0) = 0.
-/

namespace OMA.S_mo_371240_c2

theorem main : ∀ n : ℕ,
    ((∃ x y : ℤ, (n : ℤ) = x ^ 2 + y ^ 2) ∧ ∃ m : ℕ, m.totient = n) ↔
    n = 0 ∨
      ((∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n)) ∧
       ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p - 1 ∈ n.divisors) ∧
         (∏ p ∈ P, (p - 1)) ∣ n ∧
         (n / ∏ p ∈ P, (p - 1)).primeFactors ⊆ P) := by
  sorry

end OMA.S_mo_371240_c2
