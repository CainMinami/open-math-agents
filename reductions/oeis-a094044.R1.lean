import OMAStatements.S_oeis_a094044

-- Reduction oeis-a094044.R1 of A094044: Alternate prime and nonprime numbers not included earlier such that every concatenation of a pair of terms is a prime: a(2n) is no
-- Credit: @adavidzh

namespace OMA.R_oeis_a094044_R1
open OMA.S_oeis_a094044

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → Odd k → ¬ 5 ∣ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → Odd k → ¬ 5 ∣ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a094044.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a094044_R1
