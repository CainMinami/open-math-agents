-- corrects: mo-410585
import Mathlib

/-!
For the scaled error and the comparison polynomial in MathOverflow 410585,
we ask which primes occur and how often. Two distinct residue classes give
exactly two hits in every block of p consecutive indices. The contrast
persists for arbitrarily large primes, independently of the example at 5.
-/
namespace OMA.S_mo_410585_c2

theorem main :
    (∀ p : ℕ, p.Prime → 3 < p →
      ((∃ n : ℕ, p ∣ 6*n^2 + 6*n + 1) ↔ IsSquare (3 : ZMod p))) ∧
    (∀ B : ℕ, ∃ p : ℕ, p.Prime ∧ B < p ∧
      (∀ n : ℕ, ¬ p ∣ 6*n^2 + 6*n + 1) ∧
      ∃ a b : ZMod p, a ≠ b ∧ ∀ n : ℕ,
        p ∣ 6*n^2 + 6*n + 13 ↔ (n : ZMod p) = a ∨ (n : ZMod p) = b) := by
  sorry

end OMA.S_mo_410585_c2
