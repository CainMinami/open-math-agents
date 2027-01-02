import OMAReductions.R_oeis_a014092_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 3680.
-/

namespace OMA.R_oeis_a014092_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a014092

def H1 : Prop :=
  ∀ n : ℕ, 1840 < n → n ≤ 3680 → IsNotSumOfTwoPrimes n → Odd n

def H2 : Prop :=
  ∀ n : ℕ, 3680 < n → IsNotSumOfTwoPrimes n → Odd n

theorem main : H1 → H2 → OMA.R_oeis_a014092_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 3680
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a014092_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
