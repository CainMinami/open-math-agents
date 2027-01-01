import OMAStatements.S_oeis_a086519

-- Reduction oeis-a086519.R1 of A086519: a(n) is the least prime not already used such that (a(n)+a(n-1))/2 is prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a086519_R1
open OMA.S_oeis_a086519

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime → p % 12 = 7 → ∃ n : ℕ, a n = p

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime → p % 12 = 7 → ∃ n : ℕ, a n = p

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a086519.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a086519_R1
