import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3_H1_R1_H1_R1

/-!
Refine H2 at m = 604.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3_H1_R1_H1_R1_H2_R1

open Erdos142

def H1 : Prop :=
  ∀ m : ℕ, 302 < m → m ≤ 604 → ∃ C : ℝ, ∀ j : ℕ,
    (r (2 ^ m) (2 ^ (j + 1)) : ℝ) / (2 : ℝ) ^ j ≤
      C / ((j : ℝ) + 1) ^ 3

def H2 : Prop :=
  ∀ m : ℕ, 604 < m → ∃ C : ℝ, ∀ j : ℕ,
    (r (2 ^ m) (2 ^ (j + 1)) : ℝ) / (2 : ℝ) ^ j ≤
      C / ((j : ℝ) + 1) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3_H1_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 604
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3_H1_R1_H1_R1_H2_R1
