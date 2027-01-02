import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H3_R1_H2_R1_H2_R1

/-!
Refine H2 at b = 1474.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R1_H2_R1_H2_R1_H2_R1

open CollatzConjecture
open Classical

def H1 : Prop :=
  ∀ b : ℕ, 737 < b → b ≤ 1474 → b % 432 = 5 → Odd b →
    (∀ j m : ℕ,
      Odd ((2 ^ (2 * j + 1) * b - 1) / 3) ∧
      collatzStep^[2 * j + 2 + m] (2 ^ m * ((2 ^ (2 * j + 1) * b - 1) / 3)) = b) →
    ∃ c K₀ : ℕ, 0 < c ∧ ∀ K : ℕ, K₀ ≤ K →
      (K : ℚ) ≤ (c : ℚ) * ∑ j ∈ Finset.range K,
        (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
          (fun m => Odd m ∧ ∃ t : ℕ, collatzStep^[t] m = b)).card : ℚ) / (2 ^ j : ℚ)

def H2 : Prop :=
  ∀ b : ℕ, 1474 < b → b % 432 = 5 → Odd b →
    (∀ j m : ℕ,
      Odd ((2 ^ (2 * j + 1) * b - 1) / 3) ∧
      collatzStep^[2 * j + 2 + m] (2 ^ m * ((2 ^ (2 * j + 1) * b - 1) / 3)) = b) →
    ∃ c K₀ : ℕ, 0 < c ∧ ∀ K : ℕ, K₀ ≤ K →
      (K : ℚ) ≤ (c : ℚ) * ∑ j ∈ Finset.range K,
        (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
          (fun m => Odd m ∧ ∃ t : ℕ, collatzStep^[t] m = b)).card : ℚ) / (2 ^ j : ℚ)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 b hlo
  by_cases h : b ≤ 1474
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R1_H2_R1_H2_R1_H2_R1
