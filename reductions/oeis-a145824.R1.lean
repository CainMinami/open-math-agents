import OMAStatements.S_oeis_a145824

-- Reduction oeis-a145824.R1 of A145824: Lower twin primes p1 such that p1-1 is a square.
-- Credit: @adavidzh

namespace OMA.R_oeis_a145824_R1
open OMA.S_oeis_a145824

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p.Prime ∧ (p + 2).Prime ∧ ∃ k : ℕ, p = k ^ 2 + 1) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p.Prime ∧ (p + 2).Prime ∧ ∃ k : ℕ, p = k ^ 2 + 1) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a145824.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a145824_R1
