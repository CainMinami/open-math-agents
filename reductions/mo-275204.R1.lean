import OMAStatements.S_mo_275204

-- Reduction mo-275204.R1 of Homotopy type of spaces of functions with few critical points
-- Credit: @adavidzh

namespace OMA.R_mo_275204_R1
open OMA.S_mo_275204
open scoped ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → ¬ HeightFamilyNullHomotopic n (2 * n + 1)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → ¬ HeightFamilyNullHomotopic n (2 * n + 1)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_275204.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_mo_275204_R1
