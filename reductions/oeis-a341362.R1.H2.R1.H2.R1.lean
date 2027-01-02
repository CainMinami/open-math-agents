import OMAReductions.R_oeis_a341362_R1_H2_R1

/-!
Refine H2 at n = 2600.
-/

namespace OMA.R_oeis_a341362_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1300 < n → n ≤ 2600 → ∃ t : ℕ, Nat.iterate OMA.S_oeis_a341362.collatz t n = 1

def H2 : Prop :=
  ∀ n : ℕ, 2600 < n → ∃ t : ℕ, Nat.iterate OMA.S_oeis_a341362.collatz t n = 1

theorem main : H1 → H2 → OMA.R_oeis_a341362_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 2600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a341362_R1_H2_R1_H2_R1
