import OMAStatements.S_oeis_a335071

-- Reduction oeis-a335071.R1 of A335071: Numbers m such that the delta(m) = abs(sigma(m+1)/(m+1) - sigma(m)/(m)) is smaller than delta(k) for all k < m.
-- Credit: @adavidzh

namespace OMA.R_oeis_a335071_R1
open OMA.S_oeis_a335071
open scoped BigOperators

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n →
    divisorSum n * (n + 1) ≠ divisorSum (n + 1) * n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n →
    divisorSum n * (n + 1) ≠ divisorSum (n + 1) * n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a335071.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a335071_R1
