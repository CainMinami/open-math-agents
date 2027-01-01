import OMAStatements.S_oeis_a301510

-- Reduction oeis-a301510.R1 of A301510: Smallest positive number b such that ((b+1)^prime(n) + b^prime(n))/(2*b + 1) is prime, or 0 if no such b exists.
-- Credit: @adavidzh

namespace OMA.R_oeis_a301510_R1
open OMA.S_oeis_a301510

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime → p ≠ 2 → ∃ b : ℕ, 0 < b ∧ (((b + 1) ^ p + b ^ p) / (2 * b + 1)).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime → p ≠ 2 → ∃ b : ℕ, 0 < b ∧ (((b + 1) ^ p + b ^ p) / (2 * b + 1)).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a301510.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a301510_R1
