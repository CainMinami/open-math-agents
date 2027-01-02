import OMAReductions.R_OeisA119591_conjecture_R1_H2_R1_H1_R1

/-!
Refine H2 at a = 610.
-/

namespace OMA.R_OeisA119591_conjecture_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ a : ℕ, 305 < a → a ≤ 610 → ∃ e : ℕ, e.Prime ∧ e % a = 1 ∧ (2 ^ e - 1).Prime

def H2 : Prop :=
  ∀ a : ℕ, 610 < a → ∃ e : ℕ, e.Prime ∧ e % a = 1 ∧ (2 ^ e - 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA119591_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 a hlo
  by_cases h : a ≤ 610
  · exact h1 a hlo h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_OeisA119591_conjecture_R1_H2_R1_H1_R1_H2_R1
