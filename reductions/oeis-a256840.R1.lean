import OMAStatements.S_oeis_a256840

-- Reduction oeis-a256840.R1 of A256840: Primes of form n^2 + 20736.
-- Credit: @adavidzh

namespace OMA.R_oeis_a256840_R1
open OMA.S_oeis_a256840

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p.Prime ∧ ∃ n : ℕ, p = n ^ 2 + 20736) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p.Prime ∧ ∃ n : ℕ, p = n ^ 2 + 20736) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a256840.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a256840_R1
