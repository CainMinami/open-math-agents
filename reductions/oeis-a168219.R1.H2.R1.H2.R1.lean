import OMAReductions.R_oeis_a168219_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a168219_R1_H2_R1_H2_R1

open OMA.S_oeis_a168219

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → n ∈ a168219Set → ∃ m : ℕ, n < m ∧ m ∈ a168219Set

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → n ∈ a168219Set → ∃ m : ℕ, n < m ∧ m ∈ a168219Set

theorem main : H1 → H2 → OMA.R_oeis_a168219_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a168219_R1_H2_R1_H2_R1
