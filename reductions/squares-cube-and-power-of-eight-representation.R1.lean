import OMAStatements.S_squares_cube_and_power_of_eight_representation

-- Reduction squares-cube-and-power-of-eight-representation.R1 of Is every positive integer a sum $x^2+2y^2+z^3+8^k$? (Sun)
-- Credit: @adavidzh

namespace OMA.R_squares_cube_and_power_of_eight_representation_R1
open OMA.S_squares_cube_and_power_of_eight_representation

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ x y z k : ℕ, n = x ^ 2 + 2 * y ^ 2 + z ^ 3 + 8 ^ k

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ x y z k : ℕ, n = x ^ 2 + 2 * y ^ 2 + z ^ 3 + 8 ^ k

theorem main : H1 → H2 →
    type_of% @OMA.S_squares_cube_and_power_of_eight_representation.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_squares_cube_and_power_of_eight_representation_R1
