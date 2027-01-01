-- corrects: oeis-a157931
import Mathlib

/-!
OEIS A157931 (https://oeis.org/A157931), N. J. A. Sloane, March 14, 2009.
We strengthen the conditional intersection formula by dispensing with Goldbach.
Prime factors and summands may repeat.
-/

namespace OMA.S_oeis_a157931_c2

def IsSumTwoPrimes (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

def IsProdTwoPrimes (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * q = n

def InSeq (n : ℕ) : Prop := IsSumTwoPrimes n ∧ IsProdTwoPrimes n

theorem main : (∀ n : ℕ, Odd n → (IsSumTwoPrimes n ↔ (n - 2).Prime)) ∧
    (∀ n : ℕ, InSeq n ↔ IsProdTwoPrimes n ∧
      (Even n ∨ ∃ p : ℕ, p.Prime ∧ n = p + 2)) := by sorry

end OMA.S_oeis_a157931_c2
