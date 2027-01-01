import OMAReductions.R_OeisA53000_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (800000600, 1600001200] at x = 1200000900.
-/

namespace OMA.R_OeisA53000_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ x : ℕ, 800000600 < x → x ≤ 1200000900 → x < 132000000000000000000 →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + 1854

def H2 : Prop :=
  ∀ x : ℕ, 1200000900 < x → x ≤ 1600001200 → x < 132000000000000000000 →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + 1854

theorem main : H1 → H2 → OMA.R_OeisA53000_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 x hlo hhi
  by_cases h : x ≤ 1200000900
  · exact h1 x hlo h
  · exact h2 x (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA53000_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
