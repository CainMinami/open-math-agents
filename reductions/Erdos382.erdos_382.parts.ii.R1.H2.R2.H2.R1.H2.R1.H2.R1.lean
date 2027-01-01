import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R2_H2_R1_H2_R1

/-!
Refine H2 at k = 636.
-/

namespace OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 318 < k → k ≤ 636 → ∃ p : ℕ, p.Prime ∧ k < p ∧
    (k + 1).factorial ∣ p - 1 ∧
    ∀ i : ℕ, i ≤ k → (¬ ∃ t : ℕ, i = t ^ 2) →
      ∃ a b : ℕ, a ≤ p ∧ b ≤ p ∧ p ≤ a * b ∧ a * b ∣ p ^ 2 - i

def H2 : Prop :=
  ∀ k : ℕ, 636 < k → ∃ p : ℕ, p.Prime ∧ k < p ∧
    (k + 1).factorial ∣ p - 1 ∧
    ∀ i : ℕ, i ≤ k → (¬ ∃ t : ℕ, i = t ^ 2) →
      ∃ a b : ℕ, a ≤ p ∧ b ≤ p ∧ p ≤ a * b ∧ a * b ∣ p ^ 2 - i

theorem main : H1 → H2 → OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 636
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R2_H2_R1_H2_R1_H2_R1
