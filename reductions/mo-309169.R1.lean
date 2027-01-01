import OMAStatements.S_mo_309169

-- Reduction mo-309169.R1 of When does the first subgroup growth function grow?
-- Credit: @adavidzh

namespace OMA.R_mo_309169_R1
open OMA.S_mo_309169

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℝ), C ≤ 1 ∧ 1 < C ∧ ∀ n : ℕ, 1 ≤ n → a n ≤ a ⌈C * n⌉₊

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℝ), ¬ C ≤ 1 ∧ 1 < C ∧ ∀ n : ℕ, 1 ≤ n → a n ≤ a ⌈C * n⌉₊

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_309169.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_mo_309169_R1
