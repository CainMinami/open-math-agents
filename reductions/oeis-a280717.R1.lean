import OMAStatements.S_oeis_a280717

-- Reduction oeis-a280717.R1 of A280717: Given a prime number p, let b = -p and c = p^2. Assuming that the polynomial P(x) := x^2+b*x+c takes at least one prime value for 
-- Credit: @adavidzh

namespace OMA.R_oeis_a280717_R1
open OMA.S_oeis_a280717

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ x : ℕ, 0 < x ∧ x < a n ∧ (P (a n) x).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ x : ℕ, 0 < x ∧ x < a n ∧ (P (a n) x).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a280717.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a280717_R1
