import OMAReductions.R_oeis_a268197_R1_H2_R1

/-!
Refine H2 at n = 20020.
-/

namespace OMA.R_oeis_a268197_R1_H2_R1_H2_R1

open OMA.S_oeis_a268197

def H1 : Prop :=
  ∀ n : ℕ, 10010 < n → n ≤ 20020 → (0 < a n ∧ (a n = 1 → n ∈ ({3, 7, 15, 23, 43, 55, 463} : Finset ℕ) ∨
      (∃ k m : ℕ, m ∈ ({1, 31, 34} : Finset ℕ) ∧ n = 4 ^ k * m)))

def H2 : Prop :=
  ∀ n : ℕ, 20020 < n → (0 < a n ∧ (a n = 1 → n ∈ ({3, 7, 15, 23, 43, 55, 463} : Finset ℕ) ∨
      (∃ k m : ℕ, m ∈ ({1, 31, 34} : Finset ℕ) ∧ n = 4 ^ k * m)))

theorem main : H1 → H2 → OMA.R_oeis_a268197_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 20020
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a268197_R1_H2_R1_H2_R1
