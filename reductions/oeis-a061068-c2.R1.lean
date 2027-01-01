import OMAStatements.S_oeis_a061068_c2

-- Reduction oeis-a061068-c2.R1 of A061068: Primes which are the sum of a prime and its subscript.
-- Credit: @adavidzh

namespace OMA.R_oeis_a061068_c2_R1
open OMA.S_oeis_a061068_c2

/-- First half. -/
def H1 : Prop :=
  { q : ℕ | (q.Prime ∧ ∃ k : ℕ, 1 ≤ k ∧ q = b k) ∧ q % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { q : ℕ | (q.Prime ∧ ∃ k : ℕ, 1 ≤ k ∧ q = b k) ∧ q % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a061068_c2.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a061068_c2_R1
