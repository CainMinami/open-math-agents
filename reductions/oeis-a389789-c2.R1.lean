import OMAStatements.S_oeis_a389789_c2

-- Reduction oeis-a389789-c2.R1 of A389789: Number of ways to write n as (2-(n mod 2))*p + q + q', where p and q are primes, and q' is the first prime after q.
-- Credit: @adavidzh

namespace OMA.R_oeis_a389789_c2_R1
open OMA.S_oeis_a389789_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 4 < n → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ 2 * n + 1 = p + prime k + prime (k + 1)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 4 < n → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ 2 * n + 1 = p + prime k + prime (k + 1)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a389789_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a389789_c2_R1
