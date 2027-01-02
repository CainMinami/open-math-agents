import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R1_H1_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R1_H1_R1_H2_R1

open Erdos142 Real

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2) →
    ∃ A c ε : ℝ, 0 < A ∧ 0 < c ∧ 0 < ε ∧ ∀ j : ℕ,
      (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j ≤ A * exp (-c * (j : ℝ) ^ ε)

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2) →
    ∃ A c ε : ℝ, 0 < A ∧ 0 < c ∧ 0 < ε ∧ ∀ j : ℕ,
      (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j ≤ A * exp (-c * (j : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R1_H1_R1_H2_R1
