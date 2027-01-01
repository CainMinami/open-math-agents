import OMAStatements.S_oeis_a083016

-- Reduction oeis-a083016.R1 of A083016: Rearrangement of primes such that the sum of two consecutive terms is a square.
-- Credit: @adavidzh

namespace OMA.R_oeis_a083016_R1
open OMA.S_oeis_a083016

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → ∃ q : ℕ, Nat.Prime q ∧ q ∉ seqRev n ∧ IsSquare ((seqRev n).headD 2 + q)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → ∃ q : ℕ, Nat.Prime q ∧ q ∉ seqRev n ∧ IsSquare ((seqRev n).headD 2 + q)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a083016.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a083016_R1
