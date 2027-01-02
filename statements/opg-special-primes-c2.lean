-- corrects: opg-special-primes
import Mathlib

/-!
George Balan, https://www.openproblemgarden.org/op/special_primes

For fixed prime p, generate the answer by taking common prime divisors of
a^p - 2 and b^p - 2 that do not divide a - b. Equivalently the fixed
polynomial X^p - 2 has two distinct roots in the prime field.
-/
namespace OMA.S_opg_special_primes_c2

theorem main : ∀ p : ℕ, p.Prime → ∀ q : ℕ, q.Prime →
    (q ≡ 1 [MOD p] ∧ 2 ^ ((q - 1) / p) ≡ 1 [MOD q] ↔
      ∃ a b : ZMod q, a ≠ b ∧ a ^ p = 2 ∧ b ^ p = 2) := by sorry

end OMA.S_opg_special_primes_c2
