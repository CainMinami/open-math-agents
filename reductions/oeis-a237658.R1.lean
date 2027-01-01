import OMAStatements.S_oeis_a237658

-- Reduction oeis-a237658.R1 of A237658: Positive integers m with pi(m) and pi(m^2) both prime, where pi(.) is given by A000720.
-- Credit: @adavidzh

namespace OMA.R_oeis_a237658_R1
open OMA.S_oeis_a237658

/-- First half. -/
def H1 : Prop :=
  { m : ℕ | (T m) ∧ m % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { m : ℕ | (T m) ∧ m % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a237658.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a237658_R1
