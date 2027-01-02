import OMAStatements.S_mo_90058

-- Reduction mo-90058.R1 of Simple discrete subgroups of Lie groups
-- Credit: @adavidzh

namespace OMA.R_mo_90058_R1
open OMA.S_mo_90058

/-- First half. -/
def H1 : Prop :=
  ∃ (n : ℕ), n % 2 = 0 ∧ ∃ (G : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℝ)), 3 ≤ n ∧ DiscreteTopology G ∧ IsSimpleGroup G ∧ ¬ Group.FG G

/-- Second half. -/
def H2 : Prop :=
  ∃ (n : ℕ), n % 2 ≠ 0 ∧ ∃ (G : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℝ)), 3 ≤ n ∧ DiscreteTopology G ∧ IsSimpleGroup G ∧ ¬ Group.FG G

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_90058.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n, _hc, hrest⟩
  exact ⟨n, hrest⟩

end OMA.R_mo_90058_R1
