import OMAStatements.S_oeis_a080208

-- Reduction oeis-a080208.R1 of A080208: a(n) is the least k such that the generalized Fermat number (k+1)^(2^n) + k^(2^n) is prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a080208_R1
open OMA.S_oeis_a080208

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ k : ℕ, Nat.Prime ((k + 1) ^ (2 ^ n) + k ^ (2 ^ n))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ k : ℕ, Nat.Prime ((k + 1) ^ (2 ^ n) + k ^ (2 ^ n))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a080208.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a080208_R1
