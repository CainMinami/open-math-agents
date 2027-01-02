import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R1_H1_R1_H1_R1_H2_R1

open Filter Finset Real

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → ∃ C : ℕ, ∀ N q : ℕ, 0 < q →
    exp ((2 + log q) ^ C) ≤ N → ∀ A ⊆ Icc 1 N,
    (N : ℝ) / q ≤ (A.card : ℝ) →
    ∃ a d : ℕ, 0 < d ∧ ∀ j < k, a + j * d ∈ A

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → ∃ C : ℕ, ∀ N q : ℕ, 0 < q →
    exp ((2 + log q) ^ C) ≤ N → ∀ A ⊆ Icc 1 N,
    (N : ℝ) / q ≤ (A.card : ℝ) →
    ∃ a d : ℕ, 0 < d ∧ ∀ j < k, a + j * d ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R1_H1_R1_H1_R1_H2_R1
