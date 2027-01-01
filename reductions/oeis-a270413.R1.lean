import OMAStatements.S_oeis_a270413

-- Reduction oeis-a270413.R1 of A270413: Numbers m such that sigma(m-1) is a prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a270413_R1
open OMA.S_oeis_a270413

/-- First half. -/
def H1 : Prop :=
  ∀ (p x y : ℕ), p % 2 = 0 → p.Prime → 1 ≤ x → 1 ≤ y → x ≠ y → ∑ d ∈ (x - 1).divisors, d = p →
    ∑ d ∈ (y - 1).divisors, d = p → p = 31

/-- Second half. -/
def H2 : Prop :=
  ∀ (p x y : ℕ), p % 2 ≠ 0 → p.Prime → 1 ≤ x → 1 ≤ y → x ≠ y → ∑ d ∈ (x - 1).divisors, d = p →
    ∑ d ∈ (y - 1).divisors, d = p → p = 31

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a270413.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p x y
  by_cases hc : p % 2 = 0
  · exact @h1 p x y hc
  · exact @h2 p x y hc

end OMA.R_oeis_a270413_R1
