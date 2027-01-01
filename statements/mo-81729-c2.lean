-- corrects: mo-81729
import Mathlib

namespace OMA.S_mo_81729_c2

/-!
MathOverflow 81729, Mersenne quasi-primes.
We classify composite Mersenne numbers with at most four positive divisors.
The two branches describe prime and composite exponents respectively.
The sum compares the cutoff with the uniform mean up to the number itself.
-/
theorem main :
    (∀ n : ℕ, 2 ≤ n →
      (¬ (mersenne n).Prime ∧ (mersenne n).divisors.card ≤ 4 ↔
        (n.Prime ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ mersenne n = p * q) ∨
        (∃ r : ℕ, r.Prime ∧ n = r ^ 2 ∧ (mersenne r).Prime ∧
          (mersenne n / mersenne r).Prime))) ∧
    (∀ n : ℕ, 9 ≤ n → 4 * mersenne n <
      ∑ k ∈ Finset.Ioc 0 (mersenne n), k.divisors.card) ∧
    (¬ (mersenne 9).Prime ∧ (mersenne 9).divisors.card = 4) ∧
    (¬ (mersenne 11).Prime ∧ (mersenne 11).divisors.card = 4) := by
  sorry

end OMA.S_mo_81729_c2
