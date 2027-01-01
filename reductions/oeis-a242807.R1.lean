import OMAStatements.S_oeis_a242807

-- Reduction oeis-a242807.R1 of A242807: Smallest lesser of twin primes (A001359) with index n, or a(n)=0, if there are no such twin primes.
-- Credit: @adavidzh

namespace OMA.R_oeis_a242807_R1
open OMA.S_oeis_a242807

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → 0 < a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → 0 < a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a242807.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a242807_R1
