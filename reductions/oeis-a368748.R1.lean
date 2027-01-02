import OMAStatements.S_oeis_a368748

-- Reduction oeis-a368748.R1 of A368748: a(n) is the number of numbers between prime(n) and prime(n+1) that are not prime powers.
-- Credit: @adavidzh

namespace OMA.R_oeis_a368748_R1
open OMA.S_oeis_a368748

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → ∃ n : ℕ, 1 ≤ n ∧ a n = k

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → ∃ n : ℕ, 1 ≤ n ∧ a n = k

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a368748.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a368748_R1
