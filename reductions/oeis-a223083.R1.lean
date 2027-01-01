import OMAStatements.S_oeis_a223083

-- Reduction oeis-a223083.R1 of A223083: Trajectory of 64 under the map n-> A006369(n).
-- Credit: @adavidzh

namespace OMA.R_oeis_a223083_R1
open OMA.S_oeis_a223083

/-- First half. -/
def H1 : Prop :=
  ∀ (i j : ℕ), i % 2 = 0 → i < j → f^[i] 64 ≠ f^[j] 64

/-- Second half. -/
def H2 : Prop :=
  ∀ (i j : ℕ), i % 2 ≠ 0 → i < j → f^[i] 64 ≠ f^[j] 64

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a223083.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro i j
  by_cases hc : i % 2 = 0
  · exact @h1 i j hc
  · exact @h2 i j hc

end OMA.R_oeis_a223083_R1
