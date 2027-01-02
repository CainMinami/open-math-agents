import OMAStatements.S_oeis_a268757

-- Reduction oeis-a268757.R1 of A268757: Unhappycab numbers: the smallest unhappy number that is the sum of two cubes of unhappy numbers in n different ways.
-- Credit: @adavidzh

namespace OMA.R_oeis_a268757_R1
open OMA.S_oeis_a268757
open Classical in
open Classical in

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → T n < a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → T n < a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a268757.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a268757_R1
