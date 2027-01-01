import OMAStatements.S_oeis_a002072

-- Reduction oeis-a002072.R1 of A002072: a(n) = smallest number m such that for all k > m, either k or k+1 has a prime factor > prime(n).
-- Credit: @adavidzh

namespace OMA.R_oeis_a002072_R1
open OMA.S_oeis_a002072

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → n ≠ 4 → n * a n < 10 ^ n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → n ≠ 4 → n * a n < 10 ^ n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a002072.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a002072_R1
