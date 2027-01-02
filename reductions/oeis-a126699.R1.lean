import OMAStatements.S_oeis_a126699

-- Reduction oeis-a126699.R1 of A126699: Lesser of twin simili-primes of order 2.
-- Credit: @adavidzh

namespace OMA.R_oeis_a126699_R1
open OMA.S_oeis_a126699

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (∃ k : ℕ, s k = p ∧ s (k + 1) = s k + 3) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (∃ k : ℕ, s k = p ∧ s (k + 1) = s k + 3) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a126699.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a126699_R1
