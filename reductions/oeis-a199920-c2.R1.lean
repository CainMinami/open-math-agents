import OMAStatements.S_oeis_a199920_c2

-- Reduction oeis-a199920-c2.R1 of A199920: Number of ways to write n = p+k with p, p+6, 6k-1 and 6k+1 all prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a199920_c2_R1
open OMA.S_oeis_a199920_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 11 < n → ∃ p k : ℕ, 1 ≤ k ∧ n = p + k ∧
    p.Prime ∧ (p + 6).Prime ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 11 < n → ∃ p k : ℕ, 1 ≤ k ∧ n = p + k ∧
    p.Prime ∧ (p + 6).Prime ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a199920_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a199920_c2_R1
