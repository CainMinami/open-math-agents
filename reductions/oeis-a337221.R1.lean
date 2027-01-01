import OMAStatements.S_oeis_a337221

-- Reduction oeis-a337221.R1 of A337221: Starts of record-length sequences of primes under iteration of the map x goes to (3*x+1)/2.
-- Credit: @adavidzh

namespace OMA.R_oeis_a337221_R1
open OMA.S_oeis_a337221

/-- First half. -/
def H1 : Prop :=
  ∀ (L : ℕ), L % 2 = 0 → ∃ p : ℕ, (∀ i < L, (step^[i] p).Prime) ∧ (∀ i, i + 1 < L → Odd (step^[i] p))

/-- Second half. -/
def H2 : Prop :=
  ∀ (L : ℕ), L % 2 ≠ 0 → ∃ p : ℕ, (∀ i < L, (step^[i] p).Prime) ∧ (∀ i, i + 1 < L → Odd (step^[i] p))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a337221.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro L
  by_cases hc : L % 2 = 0
  · exact @h1 L hc
  · exact @h2 L hc

end OMA.R_oeis_a337221_R1
