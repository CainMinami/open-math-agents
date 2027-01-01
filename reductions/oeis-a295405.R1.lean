import OMAStatements.S_oeis_a295405

-- Reduction oeis-a295405.R1 of A295405: a(n) = 1 if n^2+1 is prime, 0 otherwise.
-- Credit: @adavidzh

namespace OMA.R_oeis_a295405_R1
open OMA.S_oeis_a295405

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (a n = 1) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (a n = 1) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a295405.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a295405_R1
