import OMAStatements.S_oeis_a062772

-- Reduction oeis-a062772.R1 of A062772: Smallest prime larger than square of n-th prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a062772_R1
open OMA.S_oeis_a062772

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → Even k → 4 < k →
    {n : ℕ | 1 ≤ n ∧ a n - b n = k}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → Even k → 4 < k →
    {n : ℕ | 1 ≤ n ∧ a n - b n = k}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a062772.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a062772_R1
