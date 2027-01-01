import OMAStatements.S_oeis_a202998

-- Reduction oeis-a202998.R1 of A202998: Previous integer to m^2/n where m is the next odd prime after n (n excluded).
-- Credit: @adavidzh

namespace OMA.R_oeis_a202998_R1
open OMA.S_oeis_a202998

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∀ k : ℕ, 1 < k → k * n < nextOddPrime n ^ 2 →
      ∃ p : ℕ, Nat.Prime p ∧ (k - 1) * n ≤ p ∧ p ≤ k * n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∀ k : ℕ, 1 < k → k * n < nextOddPrime n ^ 2 →
      ∃ p : ℕ, Nat.Prime p ∧ (k - 1) * n ≤ p ∧ p ≤ k * n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a202998.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a202998_R1
