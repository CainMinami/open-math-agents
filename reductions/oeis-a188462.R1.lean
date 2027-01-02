import OMAStatements.S_oeis_a188462

-- Reduction oeis-a188462.R1 of A188462: Least number of 5th powers needed to represent n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a188462_R1
open OMA.S_oeis_a188462

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ ∀ n ≥ N, a n ≤ 6

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ ∀ n ≥ N, a n ≤ 6

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a188462.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_oeis_a188462_R1
