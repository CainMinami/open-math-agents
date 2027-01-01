import OMAStatements.S_oeis_a225040

-- Reduction oeis-a225040.R1 of A225040: a(n) is the position of prime(n) in A225039, and a(n)=0, if prime(n) is not in A225039.
-- Credit: @adavidzh

namespace OMA.R_oeis_a225040_R1
open OMA.S_oeis_a225040

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime → 5 < p → ∃ m : ℕ, 1 ≤ m ∧ A225017 m = p

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime → 5 < p → ∃ m : ℕ, 1 ≤ m ∧ A225017 m = p

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a225040.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a225040_R1
