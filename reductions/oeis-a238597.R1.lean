import OMAStatements.S_oeis_a238597

-- Reduction oeis-a238597.R1 of A238597: Number of primes p < 2*n with 2*pi(p) + 1 and p*(2n-1) - 2 both prime, where pi(.) is given by A000720.
-- Credit: @adavidzh

namespace OMA.R_oeis_a238597_R1
open OMA.S_oeis_a238597

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 < n → (0 < a n ∧ (195 < n → a n ≠ 1))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 < n → (0 < a n ∧ (195 < n → a n ≠ 1))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a238597.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a238597_R1
