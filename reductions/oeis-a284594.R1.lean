import OMAStatements.S_oeis_a284594

-- Reduction oeis-a284594.R1 of A284594: Numbers whose square has a prime number of partitions.
-- Credit: @adavidzh

namespace OMA.R_oeis_a284594_R1
open OMA.S_oeis_a284594

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | ((partNum (n ^ 2)).Prime) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | ((partNum (n ^ 2)).Prime) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a284594.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a284594_R1
