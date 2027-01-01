import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R5_H2_R1_H2_R1

/-!
Refine H2 at k = 608.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R5_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 608 → ∃ C₀ c₀ ε : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 0 < ε ∧
    ∀ t : ℕ, 1 ≤ t → (Erdos142.r k (3 ^ (2 ^ t)) : ℝ) ≤
      C₀ * (3 : ℝ) ^ (2 ^ t : ℕ) * Real.exp (-c₀ * ((2 ^ t : ℕ) : ℝ) ^ ε)

def H2 : Prop :=
  ∀ k : ℕ, 608 < k → ∃ C₀ c₀ ε : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 0 < ε ∧
    ∀ t : ℕ, 1 ≤ t → (Erdos142.r k (3 ^ (2 ^ t)) : ℝ) ≤
      C₀ * (3 : ℝ) ^ (2 ^ t : ℕ) * Real.exp (-c₀ * ((2 ^ t : ℕ) : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R5_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 608
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R5_H2_R1_H2_R1_H2_R1
