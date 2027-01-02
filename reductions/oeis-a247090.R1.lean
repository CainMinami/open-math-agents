import OMAStatements.S_oeis_a247090

-- Reduction oeis-a247090.R1 of A247090: Eric Rowland's generalization of A132199 as a rectangular array A read by upward antidiagonals.
-- Credit: @adavidzh

namespace OMA.R_oeis_a247090_R1
open OMA.S_oeis_a247090

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n →
    ∃ N : ℕ, 1 ≤ N ∧ ∀ j : ℕ, N < j → A n j = 1 ∨ (A n j).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n →
    ∃ N : ℕ, 1 ≤ N ∧ ∀ j : ℕ, N < j → A n j = 1 ∨ (A n j).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a247090.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a247090_R1
