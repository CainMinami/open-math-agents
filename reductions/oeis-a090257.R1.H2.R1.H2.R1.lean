import OMAReductions.R_oeis_a090257_R1_H2_R1

/-!
Refine H2 at n = 12.
-/

namespace OMA.R_oeis_a090257_R1_H2_R1_H2_R1

open OMA.S_oeis_a090257

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 12 → ∃ m : ℕ, 0 < m ∧ IsSquare m ∧
      ((s n).1 * 10 ^ (Nat.digits 10 m).length + m).Prime

def H2 : Prop :=
  ∀ n : ℕ, 12 < n → ∃ m : ℕ, 0 < m ∧ IsSquare m ∧
      ((s n).1 * 10 ^ (Nat.digits 10 m).length + m).Prime

theorem main : H1 → H2 → OMA.R_oeis_a090257_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 12
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a090257_R1_H2_R1_H2_R1
