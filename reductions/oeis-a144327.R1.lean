import OMAStatements.S_oeis_a144327

-- Reduction oeis-a144327.R1 of A144327: Prime numbers p such that p - 1 is the fourth a-figurate number and nineteenth b-figurate number for some a and b.
-- Credit: @adavidzh

namespace OMA.R_oeis_a144327_R1
open OMA.S_oeis_a144327

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (IsA144327 p ∧ ¬ Nat.Prime (2 ^ p - 1)) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (IsA144327 p ∧ ¬ Nat.Prime (2 ^ p - 1)) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a144327.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a144327_R1
