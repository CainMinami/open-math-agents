import OMAStatements.S_oeis_a169586

-- Reduction oeis-a169586.R1 of A169586: Primes p in A168540 for which q = 3^3 + 10^2*p^3 (A168487) is prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a169586_R1
open OMA.S_oeis_a169586

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p.Prime ∧ (100 * p ^ 3 + 27).Prime) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p.Prime ∧ (100 * p ^ 3 + 27).Prime) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a169586.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a169586_R1
