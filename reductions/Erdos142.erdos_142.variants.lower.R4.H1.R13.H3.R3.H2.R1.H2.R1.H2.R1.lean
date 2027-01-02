import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3_H2_R1_H2_R1

/-!
Refine H2 at k = 30.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3_H2_R1_H2_R1_H2_R1

open Erdos142 Filter Real Finset

def H1 : Prop :=
  ∀ k : ℕ, 15 < k → k ≤ 30 → ∃ ε C : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, (r k (2 ^ (2 ^ m)) : ℝ) / (2 : ℝ) ^ (2 ^ m) ≤ C * (2 : ℝ) ^ (-((1 + 2 * ε) * (m : ℝ)))

def H2 : Prop :=
  ∀ k : ℕ, 30 < k → ∃ ε C : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, (r k (2 ^ (2 ^ m)) : ℝ) / (2 : ℝ) ^ (2 ^ m) ≤ C * (2 : ℝ) ^ (-((1 + 2 * ε) * (m : ℝ)))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 30
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3_H2_R1_H2_R1_H2_R1
