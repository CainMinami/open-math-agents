import OMAStatements.S_oeis_a086553

-- Reduction oeis-a086553.R1 of A086553: a(1) = 1, a(n) = smallest number not included earlier such that both a(n) + 1 and a(n)*a(n-1) + 1 are primes.
-- Credit: @adavidzh

namespace OMA.R_oeis_a086553_R1
open OMA.S_oeis_a086553

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime → ∃ n : ℕ, a n = p - 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime → ∃ n : ℕ, a n = p - 1

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a086553.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a086553_R1
