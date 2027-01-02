import OMAReductions.R_oeis_a187714_R1_H2_R1_H1_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_oeis_a187714_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a187714

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 600 → m < 3574347584857104403 → 3 ∣ m → m % 4 = 3 → ¬ IsRiesel m

def H2 : Prop :=
  ∀ m : ℕ, 600 < m → m < 3574347584857104403 → 3 ∣ m → m % 4 = 3 → ¬ IsRiesel m

theorem main : H1 → H2 → OMA.R_oeis_a187714_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 600
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a187714_R1_H2_R1_H1_R1_H2_R1
