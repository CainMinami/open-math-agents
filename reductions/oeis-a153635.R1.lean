import OMAStatements.S_oeis_a153635

-- Reduction oeis-a153635.R1 of A153635: Primes of the form 4*x^3 + 27*y^2, with x positive or negative.
-- Credit: @adavidzh

namespace OMA.R_oeis_a153635_R1
open OMA.S_oeis_a153635

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (InSeq p) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (InSeq p) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a153635.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a153635_R1
