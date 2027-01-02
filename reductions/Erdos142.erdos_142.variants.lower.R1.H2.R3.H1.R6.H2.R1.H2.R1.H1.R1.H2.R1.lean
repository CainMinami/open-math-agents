import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at j = 606.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R1_H1_R1_H2_R1

open Finset Real Filter

def H1 : Prop :=
  ∀ j : ℕ, 303 < j → j ≤ 606 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ B : Finset ℕ, B ⊆ Icc 1 (2 ^ n) →
      (∀ a d : ℕ, 0 < d → ¬ ∀ i ≤ j, a + i * d ∈ B) →
      (((B ×ˢ Icc 1 (2 ^ n)).filter fun p =>
        ∀ i ∈ range j, p.1 + i * p.2 ∈ B).card : ℝ) ≤
          (2 : ℝ) ^ (2 * n) * exp (-(n : ℝ) ^ c)

def H2 : Prop :=
  ∀ j : ℕ, 606 < j → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ B : Finset ℕ, B ⊆ Icc 1 (2 ^ n) →
      (∀ a d : ℕ, 0 < d → ¬ ∀ i ≤ j, a + i * d ∈ B) →
      (((B ×ˢ Icc 1 (2 ^ n)).filter fun p =>
        ∀ i ∈ range j, p.1 + i * p.2 ∈ B).card : ℝ) ≤
          (2 : ℝ) ^ (2 * n) * exp (-(n : ℝ) ^ c)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 j hlo
  by_cases h : j ≤ 606
  · exact h1 j hlo h
  · exact h2 j (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R1_H1_R1_H2_R1
