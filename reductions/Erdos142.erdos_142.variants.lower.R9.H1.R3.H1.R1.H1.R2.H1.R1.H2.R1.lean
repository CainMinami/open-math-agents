import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R1_H1_R2_H1_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R1_H1_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → ∃ D : ℝ, 0 ≤ D ∧ ∀ (A : Finset ℕ),
    (A : Set ℕ).IsAPOfLengthFree k → ∀ j : ℕ,
      ((A ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) ≤
        (2 : ℝ) ^ j * D / (j + 1 : ℝ) ^ 2

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → ∃ D : ℝ, 0 ≤ D ∧ ∀ (A : Finset ℕ),
    (A : Set ℕ).IsAPOfLengthFree k → ∀ j : ℕ,
      ((A ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) ≤
        (2 : ℝ) ^ j * D / (j + 1 : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R1_H1_R2_H1_R1_H2_R1
