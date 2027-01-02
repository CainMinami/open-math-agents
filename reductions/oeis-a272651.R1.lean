import OMAStatements.S_oeis_a272651

-- Reduction oeis-a272651.R1 of A272651: The no-3-in-line problem: maximal number of points from an n X n square grid so that no three lie on a line.
-- Credit: @adavidzh

namespace OMA.R_oeis_a272651_R1
open OMA.S_oeis_a272651

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ ∀ n : ℕ, N ≤ n → a n < 2 * n

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ ∀ n : ℕ, N ≤ n → a n < 2 * n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a272651.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_oeis_a272651_R1
