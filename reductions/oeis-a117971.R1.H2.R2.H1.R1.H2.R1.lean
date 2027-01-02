import OMAReductions.R_oeis_a117971_R1_H2_R2_H1_R1

/-!
Refine H2 at t = 600.
-/

namespace OMA.R_oeis_a117971_R1_H2_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ t : ℕ, 300 < t → t ≤ 600 → 3 ^ 45 < 3 * t + 1 →
    2 ∈ Nat.digits 3 ((4 ^ (3 * t + 1) - 1) / 9)

def H2 : Prop :=
  ∀ t : ℕ, 600 < t → 3 ^ 45 < 3 * t + 1 →
    2 ∈ Nat.digits 3 ((4 ^ (3 * t + 1) - 1) / 9)

theorem main : H1 → H2 → OMA.R_oeis_a117971_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 t hlo
  by_cases h : t ≤ 600
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a117971_R1_H2_R2_H1_R1_H2_R1
