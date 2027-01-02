import OMAStatements.S_oeis_a350340

-- Reduction oeis-a350340.R3 of A350340: a(n) is the smallest k such that k^2 is an abelian order with precisely 2^n groups.
-- Credit: @adavidzh

namespace OMA.R_oeis_a350340_R3
open OMA.S_oeis_a350340

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → Nat.minFac (a n) ≤ Nat.minFac (a (n + 1))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → Nat.minFac (a n) ≤ Nat.minFac (a (n + 1))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a350340.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a350340_R3
