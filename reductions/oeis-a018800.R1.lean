import OMAStatements.S_oeis_a018800

-- Reduction oeis-a018800.R1 of A018800: Smallest prime that begins with n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a018800_R1
open OMA.S_oeis_a018800

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n → ∀ d k : ℕ, BeginsWith n (a n) d k → k < n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n → ∀ d k : ℕ, BeginsWith n (a n) d k → k < n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a018800.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a018800_R1
