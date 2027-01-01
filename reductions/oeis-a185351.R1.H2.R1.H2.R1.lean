import OMAReductions.R_oeis_a185351_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a185351_R1_H2_R1_H2_R1

open OMA.S_oeis_a185351
open ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → IsPerfect n → n % 324 = 81 → False

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → IsPerfect n → n % 324 = 81 → False

theorem main : H1 → H2 → OMA.R_oeis_a185351_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a185351_R1_H2_R1_H2_R1
