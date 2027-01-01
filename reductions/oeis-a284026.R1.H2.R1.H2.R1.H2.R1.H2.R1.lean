import OMAReductions.R_oeis_a284026_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at t = 644.
-/

namespace OMA.R_oeis_a284026_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a284026

def H1 : Prop :=
  ∀ t : ℕ, 322 < t → t ≤ 644 → t % 4 = 1 → cell 782 (t + 4) 4 1 = cell 782 t 4 1

def H2 : Prop :=
  ∀ t : ℕ, 644 < t → t % 4 = 1 → cell 782 (t + 4) 4 1 = cell 782 t 4 1

theorem main : H1 → H2 → OMA.R_oeis_a284026_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 t hlo
  by_cases h : t ≤ 644
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a284026_R1_H2_R1_H2_R1_H2_R1_H2_R1
