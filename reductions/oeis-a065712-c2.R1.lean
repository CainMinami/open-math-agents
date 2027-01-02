import OMAStatements.S_oeis_a065712_c2

-- Reduction oeis-a065712-c2.R1 of A065712: Number of 1's in decimal expansion of 2^n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a065712_c2_R1
open OMA.S_oeis_a065712_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (x : ℕ), x % 2 = 0 → {n : ℕ | a n = x}.Finite

/-- Second half. -/
def H2 : Prop :=
  ∀ (x : ℕ), x % 2 ≠ 0 → {n : ℕ | a n = x}.Finite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a065712_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro x
  by_cases hc : x % 2 = 0
  · exact @h1 x hc
  · exact @h2 x hc

end OMA.R_oeis_a065712_c2_R1
