import OMAStatements.S_oeis_a293190

-- Reduction oeis-a293190.R1 of A293190: a(n) = |{A001597(n) <= k <= A001597(n+1): 2*k^2-1 is prime}|.
-- Credit: @adavidzh

namespace OMA.R_oeis_a293190_R1
open OMA.S_oeis_a293190

/-- First half. -/
def H1 : Prop :=
  ∀ (a b : ℕ), a % 2 = 0 → IsPerfectPower a → IsPerfectPower b → 0 < a → a < b →
      ∃ z : ℕ, a ≤ z ∧ z ≤ b ∧ (2 * z ^ 2 - 1).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (a b : ℕ), a % 2 ≠ 0 → IsPerfectPower a → IsPerfectPower b → 0 < a → a < b →
      ∃ z : ℕ, a ≤ z ∧ z ≤ b ∧ (2 * z ^ 2 - 1).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a293190.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a b
  by_cases hc : a % 2 = 0
  · exact @h1 a b hc
  · exact @h2 a b hc

end OMA.R_oeis_a293190_R1
