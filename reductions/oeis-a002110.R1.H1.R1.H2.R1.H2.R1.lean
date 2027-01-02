import OMAReductions.R_oeis_a002110_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 610.
-/

namespace OMA.R_oeis_a002110_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a002110

def H1 : Prop :=
  ∀ n : ℕ, 305 < n → n ≤ 610 → Odd n → ∃ p q : ℕ, GoodPair n p q

def H2 : Prop :=
  ∀ n : ℕ, 610 < n → Odd n → ∃ p q : ℕ, GoodPair n p q

theorem main : H1 → H2 → OMA.R_oeis_a002110_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 610
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002110_R1_H1_R1_H2_R1_H2_R1
