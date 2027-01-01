import OMAStatements.S_oeis_a322154

-- Reduction oeis-a322154.R1 of A322154: Numbers k satisfying gcd(k^2, sigma(k^2)) > sigma(k), where sigma is the sum-of-divisors function.
-- Credit: @adavidzh

namespace OMA.R_oeis_a322154_R1
open OMA.S_oeis_a322154

/-- First half. -/
def H1 : Prop :=
  ∀ (N q k n : ℕ), N % 2 = 0 → Nat.Perfect N → Odd N → q.Prime → q % 4 = 1 → k % 4 = 1 →
    Nat.Coprime q n → N = q ^ k * n ^ 2 → k = 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (N q k n : ℕ), N % 2 ≠ 0 → Nat.Perfect N → Odd N → q.Prime → q % 4 = 1 → k % 4 = 1 →
    Nat.Coprime q n → N = q ^ k * n ^ 2 → k = 1

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a322154.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N q k n
  by_cases hc : N % 2 = 0
  · exact @h1 N q k n hc
  · exact @h2 N q k n hc

end OMA.R_oeis_a322154_R1
