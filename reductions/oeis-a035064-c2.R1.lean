import OMAStatements.S_oeis_a035064_c2

-- Reduction oeis-a035064-c2.R1 of A035064: Numbers k such that 2^k does not contain the digit 9 (probably finite).
-- Credit: @adavidzh

namespace OMA.R_oeis_a035064_c2_R1
open OMA.S_oeis_a035064_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 108 < k → 9 ∈ Nat.digits 10 (2 ^ k)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 108 < k → 9 ∈ Nat.digits 10 (2 ^ k)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a035064_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a035064_c2_R1
