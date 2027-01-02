import OMAStatements.S_oeis_a293213

-- Reduction oeis-a293213.R1 of A293213: Primes p with phi(p-1) a primitive root modulo p, where phi(.) is Euler's totient function (A000010).
-- Credit: @adavidzh

namespace OMA.R_oeis_a293213_R1
open OMA.S_oeis_a293213

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (T p) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (T p) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a293213.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a293213_R1
