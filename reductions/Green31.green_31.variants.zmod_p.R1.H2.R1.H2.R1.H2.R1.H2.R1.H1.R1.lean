import OMAReductions.R_Green31_green_31_variants_zmod_p_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (600, 1200] at k = 900.
-/

namespace OMA.R_Green31_green_31_variants_zmod_p_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 600 < k → k ≤ 900 → ∃ P : ℕ, ∀ p : ℕ, p.Prime → p % 4 = 3 → P ≤ p →
    ∃ T : Finset (ZMod p), IsSidon (T : Set (ZMod p)) ∧
      (k : ℤ) * ((p : ℤ) - (T.card : ℤ) ^ 2) ≤ (p : ℤ)

def H2 : Prop :=
  ∀ k : ℕ, 900 < k → k ≤ 1200 → ∃ P : ℕ, ∀ p : ℕ, p.Prime → p % 4 = 3 → P ≤ p →
    ∃ T : Finset (ZMod p), IsSidon (T : Set (ZMod p)) ∧
      (k : ℤ) * ((p : ℤ) - (T.card : ℤ) ^ 2) ≤ (p : ℤ)

theorem main : H1 → H2 → OMA.R_Green31_green_31_variants_zmod_p_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 900
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Green31_green_31_variants_zmod_p_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
