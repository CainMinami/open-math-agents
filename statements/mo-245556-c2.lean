-- corrects: mo-245556
import Mathlib

/-!
MathOverflow 245556 asks for results on composite solutions for integer multipliers,
especially primes. We bound every prime multiplicity, classify prime power solutions,
and give existence for every multiplier except the units (the original Lehmer case).
For a prime multiplier p, the only composite prime power solution is p².
-/
namespace OMA.S_mo_245556_c2

def solves (a : ℤ) (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ (n.totient : ℤ) ∣ a * ((n : ℤ) - 1)

theorem main :
    (∀ (a : ℤ) (n q k : ℕ), solves a n → q.Prime → q ^ (k + 1) ∣ n →
      (q : ℤ) ^ k ∣ a) ∧
    (∀ (a : ℤ) (q k : ℕ), q.Prime → 0 < k →
      (solves a (q ^ (k + 1)) ↔ (q : ℤ) ^ k ∣ a)) ∧
    (∀ a : ℤ, a.natAbs ≠ 1 → ∃ n : ℕ, solves a n) ∧
    (∀ p : ℕ, p.Prime → solves p (p ^ 2) ∧
      ∀ q k : ℕ, q.Prime → 0 < k → solves p (q ^ (k + 1)) → q = p ∧ k = 1) := by sorry

end OMA.S_mo_245556_c2
