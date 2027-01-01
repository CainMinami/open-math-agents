import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 610.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 305 < k → k ≤ 610 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    (r k p : ℝ) ≤ C * (p : ℝ) /
      (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 3)

def H2 : Prop :=
  ∀ k : ℕ, 610 < k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    (r k p : ℝ) ≤ C * (p : ℝ) /
      (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 3)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 610
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1
