import OMAStatements.S_oeis_a369184

-- Reduction oeis-a369184.R1 of A369184: a(n) is the first positive number that has exactly n anagrams which have 3 prime divisors, counted by multiplicity, or 0 if there 
-- Credit: @adavidzh

namespace OMA.R_oeis_a369184_R1
open OMA.S_oeis_a369184

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a369184.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a369184_R1
