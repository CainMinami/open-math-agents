import OMAStatements.S_oeis_a246488

-- Reduction oeis-a246488.R1 of A246488: Gridgeman pairs in increasing order: pairs of palindromic primes which differ only in their middle digits whose difference is equa
-- Credit: @adavidzh

namespace OMA.R_oeis_a246488_R1
open OMA.S_oeis_a246488

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (IsGridgemanLower p) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (IsGridgemanLower p) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a246488.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a246488_R1
