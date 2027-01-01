import OMAStatements.S_oeis_a224481

-- Reduction oeis-a224481.R1 of A224481: Positive integers x such that x^2 - 34 is the average of a twin prime pair.
-- Credit: @adavidzh

namespace OMA.R_oeis_a224481_R1
open OMA.S_oeis_a224481

/-- First half. -/
def H1 : Prop :=
  { x : ℕ | (0 < x ∧ (x ^ 2 - 35).Prime ∧ (x ^ 2 - 33).Prime) ∧ x % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { x : ℕ | (0 < x ∧ (x ^ 2 - 35).Prime ∧ (x ^ 2 - 33).Prime) ∧ x % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a224481.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a224481_R1
