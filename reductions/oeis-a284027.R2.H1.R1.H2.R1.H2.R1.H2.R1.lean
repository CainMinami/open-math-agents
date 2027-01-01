import OMAReductions.R_oeis_a284027_R2_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at t = 652.
-/

namespace OMA.R_oeis_a284027_R2_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a284027

def H1 : Prop :=
  ∀ t : ℕ, 326 < t → t ≤ 652 → cell 782 (t + 6) 2 1 = cell 782 t 2 1

def H2 : Prop :=
  ∀ t : ℕ, 652 < t → cell 782 (t + 6) 2 1 = cell 782 t 2 1

theorem main : H1 → H2 → OMA.R_oeis_a284027_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 t hlo
  by_cases h : t ≤ 652
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a284027_R2_H1_R1_H2_R1_H2_R1_H2_R1
