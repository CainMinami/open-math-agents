import OMAReductions.R_SternPrime_isSternPrime_iff_R1_H1_R2_H2_R1_H2_R1

/-!
Refine H2 at q = 5286.
-/

namespace OMA.R_SternPrime_isSternPrime_iff_R1_H1_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, 2643 < q → q ≤ 5286 → q.Prime → q % 3 = 2 → (¬ ∃ b : ℕ, 0 < b ∧ q = 3 + 2 * b ^ 2) → (¬ ∃ b : ℕ, 0 < b ∧ q = 5 + 2 * b ^ 2) → ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ q % 5 ∧ (q - 18 * b ^ 2).Prime

def H2 : Prop :=
  ∀ q : ℕ, 5286 < q → q.Prime → q % 3 = 2 → (¬ ∃ b : ℕ, 0 < b ∧ q = 3 + 2 * b ^ 2) → (¬ ∃ b : ℕ, 0 < b ∧ q = 5 + 2 * b ^ 2) → ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ q % 5 ∧ (q - 18 * b ^ 2).Prime

theorem main : H1 → H2 → OMA.R_SternPrime_isSternPrime_iff_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 q hlo
  by_cases h : q ≤ 5286
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_SternPrime_isSternPrime_iff_R1_H1_R2_H2_R1_H2_R1_H2_R1
