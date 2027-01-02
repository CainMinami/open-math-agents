import OMAStatements.S_oeis_a088251_c2

-- Reduction oeis-a088251-c2.R1 of A088251: A088250(n) + 1.
-- Credit: @adavidzh

namespace OMA.R_oeis_a088251_c2_R1
open OMA.S_oeis_a088251_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n →
    ∃ k : ℕ, 1 ≤ k ∧ ∀ r : ℕ, 1 ≤ r → r ≤ n → (r * k + 1).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n →
    ∃ k : ℕ, 1 ≤ k ∧ ∀ r : ℕ, 1 ≤ r → r ≤ n → (r * k + 1).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a088251_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a088251_c2_R1
