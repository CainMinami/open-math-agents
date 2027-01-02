import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2_H1_R1_H1_R1

/-!
Refine H2 at k = 610.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2_H1_R1_H1_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 305 < k → k ≤ 610 → ∃ B : ℕ, ∀ t : ℝ, 1 ≤ t →
    ∀ N : ℕ, Real.exp ((B : ℝ) * (1 + t) ^ B) ≤ N →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
        (N : ℝ) * Real.exp (-t) < S.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 610 < k → ∃ B : ℕ, ∀ t : ℝ, 1 ≤ t →
    ∀ N : ℕ, Real.exp ((B : ℝ) * (1 + t) ^ B) ≤ N →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
        (N : ℝ) * Real.exp (-t) < S.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 610
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2_H1_R1_H1_R1_H2_R1
