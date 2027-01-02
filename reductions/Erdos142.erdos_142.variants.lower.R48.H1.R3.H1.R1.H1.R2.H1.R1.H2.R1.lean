import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R3_H1_R1_H1_R2_H1_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R3_H1_R1_H1_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → ∃ r C : ℝ, 0 < r ∧ 2 * r < 1 ∧ 0 ≤ C ∧
    ∀ j t : ℕ, 2 ^ j ≤ t → ∀ A : Finset ℕ,
      A ⊆ Finset.Ico (2 ^ t) (2 ^ (t + 1)) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
      (A.card : ℝ) ≤ (2 : ℝ) ^ t * (C * r ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → ∃ r C : ℝ, 0 < r ∧ 2 * r < 1 ∧ 0 ≤ C ∧
    ∀ j t : ℕ, 2 ^ j ≤ t → ∀ A : Finset ℕ,
      A ⊆ Finset.Ico (2 ^ t) (2 ^ (t + 1)) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
      (A.card : ℝ) ≤ (2 : ℝ) ^ t * (C * r ^ j)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R3_H1_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R3_H1_R1_H1_R2_H1_R1_H2_R1
