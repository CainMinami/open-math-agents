import OMAStatements.S_oeis_a261309

-- Reduction oeis-a261309.R3 of A261309: a(n+1) = abs(a(n) - gcd(a(n), 9n+8)), u(1) = 1.
-- Credit: @adavidzh

namespace OMA.R_oeis_a261309_R3
open OMA.S_oeis_a261309

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 < n → a n = 0 → (9 * n + 8).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 < n → a n = 0 → (9 * n + 8).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a261309.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a261309_R3
