import OMAReductions.R_oeis_a002385_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 800.
-/

namespace OMA.R_oeis_a002385_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a002385

def H1 : Prop :=
  ∀ p : ℕ, 400 < p → p ≤ 800 → IsPalindromicPrime p → IsPalindromicPrime p.primeCounting →
    Odd (Nat.digits 10 p).length → Odd (Nat.digits 10 p.primeCounting).length →
    (Nat.digits 10 p).length ≠ (Nat.digits 10 p.primeCounting).length →
    (Nat.digits 10 p.primeCounting).length ≤ (Nat.digits 10 p).length - 2 → False

def H2 : Prop :=
  ∀ p : ℕ, 800 < p → IsPalindromicPrime p → IsPalindromicPrime p.primeCounting →
    Odd (Nat.digits 10 p).length → Odd (Nat.digits 10 p.primeCounting).length →
    (Nat.digits 10 p).length ≠ (Nat.digits 10 p.primeCounting).length →
    (Nat.digits 10 p.primeCounting).length ≤ (Nat.digits 10 p).length - 2 → False

theorem main : H1 → H2 → OMA.R_oeis_a002385_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 800
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002385_R1_H2_R1_H2_R1_H2_R1
