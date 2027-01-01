import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R3_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1

open Erdos142 Filter Finset
open scoped Topology

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let M := 4 * 2 ^ n
    ∀ A : Finset (ZMod M), δ * (M : ℝ) ≤ (n : ℝ) ^ 2 * A.card →
      ∃ P : Finset (ZMod M × ZMod M), M < P.card ∧
        ∀ p ∈ P, ∀ i : Fin k, p.1 + (i.val : ZMod M) * p.2 ∈ A

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let M := 4 * 2 ^ n
    ∀ A : Finset (ZMod M), δ * (M : ℝ) ≤ (n : ℝ) ^ 2 * A.card →
      ∃ P : Finset (ZMod M × ZMod M), M < P.card ∧
        ∀ p ∈ P, ∀ i : Fin k, p.1 + (i.val : ZMod M) * p.2 ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1
