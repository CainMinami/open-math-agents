import OMAStatements.S_oeis_a224299

-- Reduction oeis-a224299.R1 of A224299: Collatz problem with rational negative numbers: number of steps to reach the end of the cycle starting with 1/(2n+1) where n is ne
-- Credit: @adavidzh

namespace OMA.R_oeis_a224299_R1
open OMA.S_oeis_a224299

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 1 ≤ m → ∃ i j : ℕ, i < j ∧
      T^[i] (-1 / (2 * (m : ℚ) - 1)) = T^[j] (-1 / (2 * (m : ℚ) - 1))

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 1 ≤ m → ∃ i j : ℕ, i < j ∧
      T^[i] (-1 / (2 * (m : ℚ) - 1)) = T^[j] (-1 / (2 * (m : ℚ) - 1))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a224299.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a224299_R1
