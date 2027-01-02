import OMAReductions.R_DubnerConjecture_dubner_conjecture_R1_H2_R1

/-!
Split H2 at n = 10300.
-/

namespace OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R1_H2_R1

open DubnerConjecture

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 10300 → n % 6 = 2 →
    ¬ IsTwinPrime (n - 3) → ¬ IsTwinPrime (n - 5) → ¬ IsTwinPrime (n - 7) →
    ¬ IsTwinPrime (n - 11) → ¬ IsTwinPrime (n - 13) → ¬ IsTwinPrime (n - 17) →
    ¬ IsTwinPrime (n - 19) →
    ∃ p q : ℕ, p.Prime ∧ (p - 2).Prime ∧ q.Prime ∧ (q - 2).Prime ∧
      31 ≤ p ∧ 31 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 1 ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 10300 < n → n % 6 = 2 →
    ¬ IsTwinPrime (n - 3) → ¬ IsTwinPrime (n - 5) → ¬ IsTwinPrime (n - 7) →
    ¬ IsTwinPrime (n - 11) → ¬ IsTwinPrime (n - 13) → ¬ IsTwinPrime (n - 17) →
    ¬ IsTwinPrime (n - 19) →
    ∃ p q : ℕ, p.Prime ∧ (p - 2).Prime ∧ q.Prime ∧ (q - 2).Prime ∧
      31 ≤ p ∧ 31 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 1 ∧ p + q = n

theorem main : H1 → H2 → OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10300
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R1_H2_R1
