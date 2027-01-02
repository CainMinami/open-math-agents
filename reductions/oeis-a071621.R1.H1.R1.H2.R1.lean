import OMAReductions.R_oeis_a071621_R1_H1_R1

/-!
Refine H2 at r = 600.
-/

namespace OMA.R_oeis_a071621_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 300 < r → r ≤ 600 → r.Prime → 17 < r → _root_.OMA.S_oeis_a071621.IsRepresentable r

def H2 : Prop :=
  ∀ r : ℕ, 600 < r → r.Prime → 17 < r → _root_.OMA.S_oeis_a071621.IsRepresentable r

theorem main : H1 → H2 → OMA.R_oeis_a071621_R1_H1_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 600
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a071621_R1_H1_R1_H2_R1
