import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at k = 614.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

open Real Filter
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 307 < k → k ≤ 614 → ∀ p : ℕ, 3 ≤ p → p.Prime → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    (E.card : ℝ) ≤ (p : ℝ) * exp (-(1 / 2 : ℝ) * log (log (p : ℝ)) ^ ((1 : ℝ) + 1))

def H2 : Prop :=
  ∀ k : ℕ, 614 < k → ∀ p : ℕ, 3 ≤ p → p.Prime → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    (E.card : ℝ) ≤ (p : ℝ) * exp (-(1 / 2 : ℝ) * log (log (p : ℝ)) ^ ((1 : ℝ) + 1))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 614
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
