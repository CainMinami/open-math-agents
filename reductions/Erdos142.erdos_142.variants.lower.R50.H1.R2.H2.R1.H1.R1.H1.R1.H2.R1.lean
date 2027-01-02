import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ A ⊆ Finset.range (2 ^ n),
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
      (A.card : ℝ) ≤ (2 : ℝ) ^ n * exp (-((n : ℝ) ^ c))

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ A ⊆ Finset.range (2 ^ n),
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
      (A.card : ℝ) ≤ (2 : ℝ) ^ n * exp (-((n : ℝ) ^ c))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1
