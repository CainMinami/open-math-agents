import OMAStatements.S_oeis_a319249

-- Reduction oeis-a319249.R1 of A319249: Greater of the pairs of twin primes in A001122.
-- Credit: @adavidzh

namespace OMA.R_oeis_a319249_R1
open OMA.S_oeis_a319249

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (inA001122 p ∧ inA001122 (p - 2)) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (inA001122 p ∧ inA001122 (p - 2)) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a319249.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a319249_R1
