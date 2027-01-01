import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 band (612, 1224] at k = 918.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

open Filter Real Finset

def H1 : Prop :=
  ∀ k : ℕ, 612 < k → k ≤ 918 → ∃ A c C : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ j : ℕ in Filter.atTop,
    (Erdos142.r k (2 ^ j) : ℝ) ≤ C * (2 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A)

def H2 : Prop :=
  ∀ k : ℕ, 918 < k → k ≤ 1224 → ∃ A c C : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ j : ℕ in Filter.atTop,
    (Erdos142.r k (2 ^ j) : ℝ) ≤ C * (2 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 918
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
