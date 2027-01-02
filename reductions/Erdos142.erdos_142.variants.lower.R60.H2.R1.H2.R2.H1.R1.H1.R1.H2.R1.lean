import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R2_H1_R1_H1_R1

/-!
Refine H2 at k = 608.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1

open Erdos142 Filter Real
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 608 → (k % 7 = 3 ∨ k % 7 = 4) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℕ in atTop,
      (r k L : ℝ) ≤ L / (log (L : ℝ)) ^ (1 + δ)

def H2 : Prop :=
  ∀ k : ℕ, 608 < k → (k % 7 = 3 ∨ k % 7 = 4) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℕ in atTop,
      (r k L : ℝ) ≤ L / (log (L : ℝ)) ^ (1 + δ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 608
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
