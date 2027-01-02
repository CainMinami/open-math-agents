import OMAReductions.R_oeis_a269361_R1_H1_R2_H2_R1_H2_R1

/-!
Refine H2 at y = 51146.
-/

namespace OMA.R_oeis_a269361_R1_H1_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a269361

def H1 : Prop :=
  ∀ y : ℕ, 25573 < y → y ≤ 51146 → y % 4 = 1 →
    ∃ u w : ℕ, 0 < u ∧ IsFibbinary u ∧ 0 < w ∧ IsFibbinary (u * w) ∧ IsFibbinary (y * w)

def H2 : Prop :=
  ∀ y : ℕ, 51146 < y → y % 4 = 1 →
    ∃ u w : ℕ, 0 < u ∧ IsFibbinary u ∧ 0 < w ∧ IsFibbinary (u * w) ∧ IsFibbinary (y * w)

theorem main : H1 → H2 → OMA.R_oeis_a269361_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 y hlo
  by_cases h : y ≤ 51146
  · exact h1 y hlo h
  · exact h2 y (Nat.lt_of_not_ge h)

end OMA.R_oeis_a269361_R1_H1_R2_H2_R1_H2_R1_H2_R1
