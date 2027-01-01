import OMAReductions.R_oeis_a391038_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1216.
-/

namespace OMA.R_oeis_a391038_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a391038

def H1 : Prop :=
  ∀ n : ℕ, 608 < n → n ≤ 1216 → (0 < n → ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧
    OneOrOddPrime r ∧ OneOrOddPrime s ∧
    n = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4)

def H2 : Prop :=
  ∀ n : ℕ, 1216 < n → (0 < n → ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧
    OneOrOddPrime r ∧ OneOrOddPrime s ∧
    n = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4)

theorem main : H1 → H2 → OMA.R_oeis_a391038_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1216
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a391038_R1_H2_R1_H2_R1_H2_R1
