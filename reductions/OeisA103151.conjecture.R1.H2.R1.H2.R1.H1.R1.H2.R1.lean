import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OeisA103151

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 600 → ¬ (60 * m + 29).Prime → ¬ (30 * m + 11).Prime →
    (∃ x y : ℕ, x + y = m ∧
      (((30 * x + 11).Prime ∧ (60 * y + 13).Prime) ∨
       ((30 * x + 17).Prime ∧ (60 * y + 1).Prime))) ∨
    (∃ x y : ℕ, x + y + 1 = m ∧
      (((30 * x + 23).Prime ∧ (60 * y + 49).Prime) ∨
       ((30 * x + 29).Prime ∧ (60 * y + 37).Prime)))

def H2 : Prop :=
  ∀ m : ℕ, 600 < m → ¬ (60 * m + 29).Prime → ¬ (30 * m + 11).Prime →
    (∃ x y : ℕ, x + y = m ∧
      (((30 * x + 11).Prime ∧ (60 * y + 13).Prime) ∨
       ((30 * x + 17).Prime ∧ (60 * y + 1).Prime))) ∨
    (∃ x y : ℕ, x + y + 1 = m ∧
      (((30 * x + 23).Prime ∧ (60 * y + 49).Prime) ∨
       ((30 * x + 29).Prime ∧ (60 * y + 37).Prime)))

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 600
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1
