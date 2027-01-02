import OMAReductions.R_oeis_a332664_R1_H4_R1_H2_R1

/-!
Refine H2 at m = 1230800.
-/

namespace OMA.R_oeis_a332664_R1_H4_R1_H2_R1_H2_R1

open OMA.S_oeis_a332664

def H1 : Prop :=
  ∀ m : ℕ, 615400 < m → m ≤ 1230800 → m ∉ NotRep 9

def H2 : Prop :=
  ∀ m : ℕ, 1230800 < m → m ∉ NotRep 9

theorem main : H1 → H2 → OMA.R_oeis_a332664_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1230800
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a332664_R1_H4_R1_H2_R1_H2_R1
