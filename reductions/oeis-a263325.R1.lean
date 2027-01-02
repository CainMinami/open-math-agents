import OMAStatements.S_oeis_a263325

-- Reduction oeis-a263325.R1 of A263325: a(n) = sigma(n)*pi(n^2), where sigma(n) is the sum of all (positive) divisors of n, and pi(x) is the number of primes not exceedin
-- Credit: @adavidzh

namespace OMA.R_oeis_a263325_R1
open OMA.S_oeis_a263325

/-- First half. -/
def H1 : Prop :=
  ∀ (m n : ℕ), m % 2 = 0 → 1 ≤ m → 1 ≤ n → a263325 m = a263325 n → m = n

/-- Second half. -/
def H2 : Prop :=
  ∀ (m n : ℕ), m % 2 ≠ 0 → 1 ≤ m → 1 ≤ n → a263325 m = a263325 n → m = n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a263325.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m n
  by_cases hc : m % 2 = 0
  · exact @h1 m n hc
  · exact @h2 m n hc

end OMA.R_oeis_a263325_R1
