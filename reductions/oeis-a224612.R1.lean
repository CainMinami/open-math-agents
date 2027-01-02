import OMAStatements.S_oeis_a224612

-- Reduction oeis-a224612.R1 of A224612: Let p = prime(n). Smallest j such that q = j*2*p^3-1, r = j*p*2*q^2-1, s = j*p*2*r^2-1, and j*p*2*s^2-1 are prime numbers.
-- Credit: @adavidzh

namespace OMA.R_oeis_a224612_R1
open OMA.S_oeis_a224612

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ j : ℕ, 1 ≤ j ∧ Good (Nat.nth Nat.Prime (n - 1)) j

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ j : ℕ, 1 ≤ j ∧ Good (Nat.nth Nat.Prime (n - 1)) j

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a224612.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a224612_R1
