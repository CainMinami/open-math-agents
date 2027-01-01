import OMAStatements.S_oeis_a269458

-- Reduction oeis-a269458.R1 of A269458: Primes p such that the numbers of negabinary evil primes and negabinary odious primes not exceeding p are equal (see comment).
-- Credit: @adavidzh

namespace OMA.R_oeis_a269458_R1
open OMA.S_oeis_a269458

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p.Prime ∧ evilCount p = odiousCount p) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p.Prime ∧ evilCount p = odiousCount p) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a269458.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a269458_R1
