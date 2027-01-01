import OMAReductions.R_oeis_a081978_R1_H2_R1_H2_R1

/-!
Refine H2 at j = 700.
-/

namespace OMA.R_oeis_a081978_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a081978

def H1 : Prop :=
  ∀ j : ℕ, 350 < j → j ≤ 700 → ¬ j.Prime → ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
    (2*u = v+1 ∨ v = 2*u+1) ∧ u.divisors.card * v.divisors.card = 2*j

def H2 : Prop :=
  ∀ j : ℕ, 700 < j → ¬ j.Prime → ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
    (2*u = v+1 ∨ v = 2*u+1) ∧ u.divisors.card * v.divisors.card = 2*j

theorem main : H1 → H2 → OMA.R_oeis_a081978_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 j hlo
  by_cases h : j ≤ 700
  · exact h1 j hlo h
  · exact h2 j (Nat.lt_of_not_ge h)

end OMA.R_oeis_a081978_R1_H2_R1_H2_R1_H2_R1
