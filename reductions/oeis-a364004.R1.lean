import OMAStatements.S_oeis_a364004

-- Reduction oeis-a364004.R1 of A364004: Orders of simple groups PSL(2,K) with exactly 4 prime divisors.
-- Credit: @adavidzh

namespace OMA.R_oeis_a364004_R1
open OMA.S_oeis_a364004

/-- First half. -/
def H1 : Prop :=
  { N : ℕ | (∃ q : ℕ, IsPrimePow q ∧ 4 ≤ q ∧ N = pslOrder q ∧ N.primeFactors.card = 4) ∧ N % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { N : ℕ | (∃ q : ℕ, IsPrimePow q ∧ 4 ≤ q ∧ N = pslOrder q ∧ N.primeFactors.card = 4) ∧ N % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a364004.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a364004_R1
