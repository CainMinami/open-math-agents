import OMAStatements.S_oeis_a273756

-- Reduction oeis-a273756.R1 of A273756: Least p for which min { x >= 0 | p + (2n+1)*x + x^2 is composite } reaches the (local) maximum given in A273770.
-- Credit: @adavidzh

namespace OMA.R_oeis_a273756_R1
open OMA.S_oeis_a273756

/-- First half. -/
def H1 : Prop :=
  ∀ (n L : ℕ), n % 2 = 0 → ∃ p : ℕ, p.Prime ∧
    ∀ x : ℕ, x < L → (p + (2 * n + 1) * x + x ^ 2).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n L : ℕ), n % 2 ≠ 0 → ∃ p : ℕ, p.Prime ∧
    ∀ x : ℕ, x < L → (p + (2 * n + 1) * x + x ^ 2).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a273756.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n L
  by_cases hc : n % 2 = 0
  · exact @h1 n L hc
  · exact @h2 n L hc

end OMA.R_oeis_a273756_R1
