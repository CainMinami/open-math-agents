import OMAReductions.R_OeisA109845_conjecture_R1_H1_R1_H1_R1

/-!
Refine H2 at b = 600.
-/

namespace OMA.R_OeisA109845_conjecture_R1_H1_R1_H1_R1_H2_R1

open OeisA109845

def H1 : Prop :=
  ∀ b : ℕ, 300 < b → b ≤ 600 → ∃ n > b, 1 < a n ∧ (2 : ZMod (a n)) ^ (a n - 1) = 1

def H2 : Prop :=
  ∀ b : ℕ, 600 < b → ∃ n > b, 1 < a n ∧ (2 : ZMod (a n)) ^ (a n - 1) = 1

theorem main : H1 → H2 → OMA.R_OeisA109845_conjecture_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 b hlo
  by_cases h : b ≤ 600
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_OeisA109845_conjecture_R1_H1_R1_H1_R1_H2_R1
