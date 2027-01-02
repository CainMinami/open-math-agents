import OMAReductions.R_oeis_a141229_R1_H2_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a141229_R1_H2_R1_H2_R1

open OMA.S_oeis_a141229

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → InA001122 p → InSeq (p ^ 3)

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p.Prime → InA001122 p → InSeq (p ^ 3)

theorem main : H1 → H2 → OMA.R_oeis_a141229_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 600
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a141229_R1_H2_R1_H2_R1
