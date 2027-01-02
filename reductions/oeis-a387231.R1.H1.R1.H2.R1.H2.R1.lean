import OMAReductions.R_oeis_a387231_R1_H1_R1_H2_R1

/-!
Refine H2 at m = 100.
-/

namespace OMA.R_oeis_a387231_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a387231

def H1 : Prop :=
  ∀ m : ℕ, 50 < m → m ≤ 100 → Odd m → ∃ n : ℕ, 1 ≤ n ∧ a n = m ^ 2

def H2 : Prop :=
  ∀ m : ℕ, 100 < m → Odd m → ∃ n : ℕ, 1 ≤ n ∧ a n = m ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a387231_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 100
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a387231_R1_H1_R1_H2_R1_H2_R1
