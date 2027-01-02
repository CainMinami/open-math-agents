import OMAReductions.R_oeis_a037084_R2_H2_R1

/-!
Refine H2 at x = 1000.
-/

namespace OMA.R_oeis_a037084_R2_H2_R1_H2_R1

open OMA.S_oeis_a037084

def H1 : Prop :=
  ∀ x : ℕ, 500 < x → x ≤ 1000 → x % 32 = 5 → ∃ k : ℕ, inCycle ((step^[k]) x)

def H2 : Prop :=
  ∀ x : ℕ, 1000 < x → x % 32 = 5 → ∃ k : ℕ, inCycle ((step^[k]) x)

theorem main : H1 → H2 → OMA.R_oeis_a037084_R2_H2_R1.H2 := by
  intro h1 h2 x hlo
  by_cases h : x ≤ 1000
  · exact h1 x hlo h
  · exact h2 x (Nat.lt_of_not_ge h)

end OMA.R_oeis_a037084_R2_H2_R1_H2_R1
