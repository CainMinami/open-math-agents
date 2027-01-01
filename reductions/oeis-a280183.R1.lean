import OMAStatements.S_oeis_a280183

-- Reduction oeis-a280183.R1 of A280183: Positions of pandigital 10-digit numbers after the decimal point in the decimal expansion of Pi.
-- Credit: @adavidzh

namespace OMA.R_oeis_a280183_R1
open OMA.S_oeis_a280183

/-- First half. -/
def H1 : Prop :=
  { j : ℕ | (1 ≤ j ∧ pandigitalAt j) ∧ j % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { j : ℕ | (1 ≤ j ∧ pandigitalAt j) ∧ j % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a280183.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a280183_R1
