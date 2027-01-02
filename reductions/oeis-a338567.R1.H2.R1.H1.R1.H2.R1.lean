import OMAReductions.R_oeis_a338567_R1_H2_R1_H1_R1

/-!
Refine H2 at p = 36722750669574095394.
-/

namespace OMA.R_oeis_a338567_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a338567

def H1 : Prop :=
  ∀ p : ℕ, 18361375334787047697 < p → p ≤ 36722750669574095394 → p.Prime → p % 4 = 1 →
    2 * (nextPrime p - p) < Nat.sqrt p

def H2 : Prop :=
  ∀ p : ℕ, 36722750669574095394 < p → p.Prime → p % 4 = 1 →
    2 * (nextPrime p - p) < Nat.sqrt p

theorem main : H1 → H2 → OMA.R_oeis_a338567_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 36722750669574095394
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a338567_R1_H2_R1_H1_R1_H2_R1
