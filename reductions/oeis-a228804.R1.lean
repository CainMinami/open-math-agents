import OMAStatements.S_oeis_a228804

-- Reduction oeis-a228804.R1 of A228804: Numbers which are not a denominator of a rational number having a continued fraction consisting entirely of 1s and 2s; complement 
-- Credit: @adavidzh

namespace OMA.R_oeis_a228804_R1
open OMA.S_oeis_a228804

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ ∀ d : ℕ, N ≤ d → IsDenominator d

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ ∀ d : ℕ, N ≤ d → IsDenominator d

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a228804.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_oeis_a228804_R1
