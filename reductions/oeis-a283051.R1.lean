import OMAStatements.S_oeis_a283051

-- Reduction oeis-a283051.R1 of A283051: Positive integers n such that none of the primes of the form k*2^n + 1 (with k odd) divide any Fermat number F(m) = 2^(2^m) + 1, m
-- Credit: @adavidzh

namespace OMA.R_oeis_a283051_R1
open OMA.S_oeis_a283051

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (InSeq n) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (InSeq n) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a283051.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a283051_R1
