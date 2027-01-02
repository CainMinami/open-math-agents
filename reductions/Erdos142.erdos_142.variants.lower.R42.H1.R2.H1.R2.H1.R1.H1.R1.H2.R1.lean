import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R1_H1_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R1_H1_R1_H2_R1

open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R42

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → k % 2 = 1 → ∃ C : ℝ, ∀ j : ℕ,
    ∀ B : Finset (ZMod (2 * 2 ^ j)),
    C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2 < B.card →
    ∃ a d : ZMod (2 * 2 ^ j), Function.Injective (fun i : Fin k => a + i.val • d) ∧
      ∀ i : Fin k, a + i.val • d ∈ B

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → k % 2 = 1 → ∃ C : ℝ, ∀ j : ℕ,
    ∀ B : Finset (ZMod (2 * 2 ^ j)),
    C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2 < B.card →
    ∃ a d : ZMod (2 * 2 ^ j), Function.Injective (fun i : Fin k => a + i.val • d) ∧
      ∀ i : Fin k, a + i.val • d ∈ B

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R1_H1_R1_H2_R1
