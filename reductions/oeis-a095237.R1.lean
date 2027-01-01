import OMAStatements.S_oeis_a095237

-- Reduction oeis-a095237.R1 of A095237: a(1)=1; then for n even, a(n)=(sum of previous terms times n) plus 1, for n odd, a(n)=(sum of previous terms times n) minus 1.
-- Credit: @adavidzh

namespace OMA.R_oeis_a095237_R1
open OMA.S_oeis_a095237

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (1 ≤ n ∧ (a n).Prime) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (1 ≤ n ∧ (a n).Prime) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a095237.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a095237_R1
