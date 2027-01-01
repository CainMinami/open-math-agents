import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2_H3_R1_H2_R1

/-!
Refine H2 at k = 608.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2_H3_R1_H2_R1_H2_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 608 → ∀ᶠ N : ℕ in atTop, ∀ r : ℕ,
    (r : ℝ) ≤ (Real.log N) ^ 4 → ∀ c : ℕ → Fin r,
    ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧
      ∀ i < k, c (a + i * d) = c a

def H2 : Prop :=
  ∀ k : ℕ, 608 < k → ∀ᶠ N : ℕ in atTop, ∀ r : ℕ,
    (r : ℝ) ≤ (Real.log N) ^ 4 → ∀ c : ℕ → Fin r,
    ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧
      ∀ i < k, c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 608
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2_H3_R1_H2_R1_H2_R1
