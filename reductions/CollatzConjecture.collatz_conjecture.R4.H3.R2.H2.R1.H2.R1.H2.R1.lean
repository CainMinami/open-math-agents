import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H3_R2_H2_R1_H2_R1

/-!
Refine H2 at u = 600.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R2_H2_R1_H2_R1_H2_R1

open CollatzConjecture
open Classical

def H1 : Prop :=
  ∀ u : ℕ, 300 < u → u ≤ 600 → u % 1152 = 13 → ∃ c K₀ : ℕ, 0 < c ∧ ∀ K : ℕ, K₀ ≤ K →
    (K : ℚ) ≤ (c : ℚ) * ∑ j ∈ Finset.range K,
      (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
        (fun m => Odd m ∧ ∃ t : ℕ, collatzStep^[t] m = u)).card : ℚ) / (2 ^ j : ℚ)

def H2 : Prop :=
  ∀ u : ℕ, 600 < u → u % 1152 = 13 → ∃ c K₀ : ℕ, 0 < c ∧ ∀ K : ℕ, K₀ ≤ K →
    (K : ℚ) ≤ (c : ℚ) * ∑ j ∈ Finset.range K,
      (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
        (fun m => Odd m ∧ ∃ t : ℕ, collatzStep^[t] m = u)).card : ℚ) / (2 ^ j : ℚ)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 u hlo
  by_cases h : u ≤ 600
  · exact h1 u hlo h
  · exact h2 u (Nat.lt_of_not_ge h)

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R2_H2_R1_H2_R1_H2_R1
