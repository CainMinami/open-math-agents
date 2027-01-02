import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R2_H1_R1

/-!
Split H2 at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R2_H1_R1_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ C A c : ℝ, 0 < C ∧ 1 < A ∧ 0 < c ∧ ∀ N : ℕ, 3 ≤ N →
    (Erdos142.r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ C A c : ℝ, 0 < C ∧ 1 < A ∧ 0 < c ∧ ∀ N : ℕ, 3 ≤ N →
    (Erdos142.r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R2_H1_R1.H2 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 303
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R2_H1_R1_H2_R1
