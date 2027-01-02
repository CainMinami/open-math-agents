import OMAReductions.R_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R1_H1_R1

-- Reduction LeinsterGroup.infinitely_many_leinster_groups.R3.H2.R1.H1.R1.H2.R1 of step LeinsterGroup.infinitely_many_leinster_groups.R3.H2.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R1_H1_R1_H2_R1

open OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 137438691328 < n → ∃ m : ℕ, n ≤ m ∧ Nat.Perfect m

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 137438691328 < n → ∃ m : ℕ, n ≤ m ∧ Nat.Perfect m

theorem main : H1 → H2 →
    OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R1_H1_R1_H2_R1
