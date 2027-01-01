import OMAStatements.S_oeis_a210184

-- Reduction oeis-a210184.R1 of A210184: Number of distinct residues of all factorials mod prime(n).
-- Credit: @adavidzh

namespace OMA.R_oeis_a210184_R1
open OMA.S_oeis_a210184

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime → p < 2 * numFactorialResidues p

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime → p < 2 * numFactorialResidues p

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a210184.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a210184_R1
