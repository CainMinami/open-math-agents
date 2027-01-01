import OMAStatements.S_oeis_a329931

-- Reduction oeis-a329931.R3 of A329931: Reversal of base-n digits of largest prime < n^3.
-- Credit: @adavidzh

namespace OMA.R_oeis_a329931_R3
open OMA.S_oeis_a329931
open Classical in

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 4 ≤ n → a n < P n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 4 ≤ n → a n < P n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a329931.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a329931_R3
