import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 30.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

open Erdos142 Filter

def H1 : Prop :=
  ∀ k : ℕ, 15 < k → k ≤ 30 → ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ p : ℕ in atTop, p.Prime → (r k p : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * δ)

def H2 : Prop :=
  ∀ k : ℕ, 30 < k → ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ p : ℕ in atTop, p.Prime → (r k p : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * δ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 30
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
