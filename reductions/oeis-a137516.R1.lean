import OMAStatements.S_oeis_a137516

-- Reduction oeis-a137516.R1 of A137516: Let 2n = p + q where p and q are primes. Take the p and q that produce the smallest product, then set a(n) = p*q - 2n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a137516_R1
open OMA.S_oeis_a137516

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n → ∃ a : ℕ, IsTerm n a

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n → ∃ a : ℕ, IsTerm n a

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a137516.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a137516_R1
