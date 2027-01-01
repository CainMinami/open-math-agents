import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 608.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset Real
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 608 → ∃ C₁ c₀ ε₀ : ℝ, 0 < C₁ ∧ 0 < c₀ ∧ 0 < ε₀ ∧ ε₀ < 1 ∧ ∃ P₀ : ℕ,
    ∀ p : ℕ, p.Prime → P₀ ≤ p →
      ∀ E : Finset (ZMod p),
        (∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin k, a + (j.val : ZMod p) * d ∉ E) →
        (E.card : ℝ) ≤ C₁ * (p : ℝ) * Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀)

def H2 : Prop :=
  ∀ k : ℕ, 608 < k → ∃ C₁ c₀ ε₀ : ℝ, 0 < C₁ ∧ 0 < c₀ ∧ 0 < ε₀ ∧ ε₀ < 1 ∧ ∃ P₀ : ℕ,
    ∀ p : ℕ, p.Prime → P₀ ≤ p →
      ∀ E : Finset (ZMod p),
        (∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin k, a + (j.val : ZMod p) * d ∉ E) →
        (E.card : ℝ) ≤ C₁ * (p : ℝ) * Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 608
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
