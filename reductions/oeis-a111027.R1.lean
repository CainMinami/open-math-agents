import OMAStatements.S_oeis_a111027

-- Reduction oeis-a111027.R1 of A111027: Wieferich primes in base 12.
-- Credit: @adavidzh

namespace OMA.R_oeis_a111027_R1
open OMA.S_oeis_a111027

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (Nat.Prime p ∧ Nat.ModEq (p ^ 2) (12 ^ (p - 1)) 1) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (Nat.Prime p ∧ Nat.ModEq (p ^ 2) (12 ^ (p - 1)) 1) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a111027.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a111027_R1
