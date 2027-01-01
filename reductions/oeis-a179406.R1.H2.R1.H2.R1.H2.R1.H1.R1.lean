import OMAReductions.R_oeis_a179406_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (403446704, 806893408] at x = 605170056.
-/

namespace OMA.R_oeis_a179406_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a179406

def H1 : Prop :=
  ∀ x : ℕ, 403446704 < x → x ≤ 605170056 → ¬ IsSquare x →
    11189593811932 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2

def H2 : Prop :=
  ∀ x : ℕ, 605170056 < x → x ≤ 806893408 → ¬ IsSquare x →
    11189593811932 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a179406_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 x hlo hhi
  by_cases h : x ≤ 605170056
  · exact h1 x hlo h
  · exact h2 x (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a179406_R1_H2_R1_H2_R1_H2_R1_H1_R1
