import OMAStatements.S_oeis_a144131

-- Reduction oeis-a144131.R1 of A144131: Primes of the form T4(n), where T4(x) = 8x^4 - 8x^2 + 1 is the fourth Chebyshev polynomial (of the first kind).
-- Credit: @adavidzh

namespace OMA.R_oeis_a144131_R1
open OMA.S_oeis_a144131

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p.Prime ∧ ∃ n : ℕ, (p : ℤ) = 8 * (n : ℤ) ^ 4 - 8 * (n : ℤ) ^ 2 + 1) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p.Prime ∧ ∃ n : ℕ, (p : ℤ) = 8 * (n : ℤ) ^ 4 - 8 * (n : ℤ) ^ 2 + 1) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a144131.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a144131_R1
