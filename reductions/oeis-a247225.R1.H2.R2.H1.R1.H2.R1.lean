import OMAReductions.R_oeis_a247225_R1_H2_R2_H1_R1

/-!
Refine H2 at r = 636.
-/

namespace OMA.R_oeis_a247225_R1_H2_R2_H1_R1_H2_R1

open OMA.S_oeis_a247225

def H1 : Prop :=
  ∀ r : ℕ, 318 < r → r ≤ 636 → 0 < a (3*r+5) ∧ a (3*r+5) ≤ 2*r + r/8 + 18

def H2 : Prop :=
  ∀ r : ℕ, 636 < r → 0 < a (3*r+5) ∧ a (3*r+5) ≤ 2*r + r/8 + 18

theorem main : H1 → H2 → OMA.R_oeis_a247225_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 636
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a247225_R1_H2_R2_H1_R1_H2_R1
