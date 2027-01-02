import OMAStatements.S_oeis_a285086

-- Reduction oeis-a285086.R1 of A285086: Numbers n such that the number of partitions of n^2+1 (=A000041(n^2+1)) is prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a285086_R1
open OMA.S_oeis_a285086

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | ((partNum (n ^ 2 + 1)).Prime) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | ((partNum (n ^ 2 + 1)).Prime) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a285086.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a285086_R1
