import OMAStatements.S_oeis_a393438

-- Reduction oeis-a393438.R1 of A393438: Let x = smallest even number missing from A390314 after A390314(n) has been found; a(n) = x/2.
-- Credit: @adavidzh

namespace OMA.R_oeis_a393438_R1
open OMA.S_oeis_a393438

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 0 < m → Even m → ∃ n : ℕ, 1 ≤ n ∧ b n = m

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 0 < m → Even m → ∃ n : ℕ, 1 ≤ n ∧ b n = m

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a393438.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a393438_R1
