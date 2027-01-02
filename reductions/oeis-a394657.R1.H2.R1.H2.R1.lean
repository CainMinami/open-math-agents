import OMAReductions.R_oeis_a394657_R1_H2_R1

/-!
Refine H2 at n = 20600.
-/

namespace OMA.R_oeis_a394657_R1_H2_R1_H2_R1

open OMA.S_oeis_a394657

def H1 : Prop :=
  ∀ n : ℕ, 10300 < n → n ≤ 20600 → ∃ p q : ℕ, InGrimm p ∧ InGrimm q ∧ p + q = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 20600 < n → ∃ p q : ℕ, InGrimm p ∧ InGrimm q ∧ p + q = 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a394657_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 20600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a394657_R1_H2_R1_H2_R1
