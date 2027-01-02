import OMAStatements.S_oeis_a210210

-- Reduction oeis-a210210.R1 of A210210: Least number k among 1, ..., n such that pi(p+2*n) - pi(p+n) = pi(p+n) - pi(p) > 0 with p = prime(k), or 0 if such a number k does
-- Credit: @adavidzh

namespace OMA.R_oeis_a210210_R1
open OMA.S_oeis_a210210

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
      Nat.primeCounting (prime k + 2 * n) - Nat.primeCounting (prime k + n) =
        Nat.primeCounting (prime k + n) - Nat.primeCounting (prime k) ∧
      0 < Nat.primeCounting (prime k + n) - Nat.primeCounting (prime k)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
      Nat.primeCounting (prime k + 2 * n) - Nat.primeCounting (prime k + n) =
        Nat.primeCounting (prime k + n) - Nat.primeCounting (prime k) ∧
      0 < Nat.primeCounting (prime k + n) - Nat.primeCounting (prime k)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a210210.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a210210_R1
