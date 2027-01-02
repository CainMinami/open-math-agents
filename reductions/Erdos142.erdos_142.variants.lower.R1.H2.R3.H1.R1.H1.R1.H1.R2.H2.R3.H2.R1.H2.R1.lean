import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R3_H2_R1

/-!
Refine H2 at k = 30.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R3_H2_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 15 < k → k ≤ 30 → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ M : ℕ in atTop, (Erdos142.r k M : ℝ) ≤ C * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε)

def H2 : Prop :=
  ∀ k : ℕ, 30 < k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ M : ℕ in atTop, (Erdos142.r k M : ℝ) ≤ C * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R3_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 30
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R3_H2_R1_H2_R1
