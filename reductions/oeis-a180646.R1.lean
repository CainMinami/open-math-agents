import OMAStatements.S_oeis_a180646

-- Reduction oeis-a180646.R1 of A180646: Numbers k such that 3 + phi(k)^3 is prime, where phi is Euler's totient function.
-- Credit: @adavidzh

namespace OMA.R_oeis_a180646_R1
open OMA.S_oeis_a180646

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p.Prime ∧ (3 + Nat.totient p ^ 3).Prime) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p.Prime ∧ (3 + Nat.totient p ^ 3).Prime) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a180646.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a180646_R1
