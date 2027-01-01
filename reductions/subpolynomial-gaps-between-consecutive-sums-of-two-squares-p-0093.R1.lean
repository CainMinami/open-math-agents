import OMAStatements.S_subpolynomial_gaps_between_consecutive_sums_of_two_squares_p_0093

-- Reduction subpolynomial-gaps-between-consecutive-sums-of-two-squares-p-0093.R1 of Subpolynomial gaps between consecutive sums of two squares
-- Credit: @adavidzh

namespace OMA.R_subpolynomial_gaps_between_consecutive_sums_of_two_squares_p_0093_R1
open OMA.S_subpolynomial_gaps_between_consecutive_sums_of_two_squares_p_0093

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n m : ℤ, n ∈ S → m ∈ S → n < m → (¬ ∃ k ∈ S, n < k ∧ k < m) →
        (m : ℝ) - n ≤ C * (n : ℝ) ^ ε

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n m : ℤ, n ∈ S → m ∈ S → n < m → (¬ ∃ k ∈ S, n < k ∧ k < m) →
        (m : ℝ) - n ≤ C * (n : ℝ) ^ ε

theorem main : H1 → H2 →
    type_of% @OMA.S_subpolynomial_gaps_between_consecutive_sums_of_two_squares_p_0093.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_subpolynomial_gaps_between_consecutive_sums_of_two_squares_p_0093_R1
