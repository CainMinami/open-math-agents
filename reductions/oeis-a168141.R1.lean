import OMAStatements.S_oeis_a168141

-- Reduction oeis-a168141.R1 of A168141: a(n) = pi(n + 1) - pi(n - 2), where pi is the prime counting function.
-- Credit: @adavidzh

namespace OMA.R_oeis_a168141_R1
open OMA.S_oeis_a168141

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (a n = 2) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (a n = 2) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a168141.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a168141_R1
