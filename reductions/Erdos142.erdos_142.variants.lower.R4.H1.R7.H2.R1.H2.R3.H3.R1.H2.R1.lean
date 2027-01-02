import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3_H3_R1

/-!
Refine H2 at K = 600.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3_H3_R1_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ K : ℕ, 300 < K → K ≤ 600 → ∃ k : ℕ, K ≤ k ∧ ∃ C c A : ℝ, 0 < C ∧ 0 < c ∧ 1 < A ∧
    ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) / (N : ℝ) ≤ C * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

def H2 : Prop :=
  ∀ K : ℕ, 600 < K → ∃ k : ℕ, K ≤ k ∧ ∃ C c A : ℝ, 0 < C ∧ 0 < c ∧ 1 < A ∧
    ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) / (N : ℝ) ≤ C * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3_H3_R1.H2 := by
  intro h1 h2 K hlo
  by_cases h : K ≤ 600
  · exact h1 K hlo h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3_H3_R1_H2_R1
