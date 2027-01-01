import OMAStatements.S_oeis_a242132_c2

-- Reduction oeis-a242132-c2.R1 of A242132: Smallest k such that (2*k*3^n+1)*2*k*3^n-1 is prime, with k not divisible by 3.
-- Credit: @adavidzh

namespace OMA.R_oeis_a242132_c2_R1
open OMA.S_oeis_a242132_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ k : ℕ, 0 < k ∧ k < 10 * n ∧ ¬ 3 ∣ k ∧
    ((2 * k * 3 ^ n + 1) * (2 * k * 3 ^ n) - 1).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ k : ℕ, 0 < k ∧ k < 10 * n ∧ ¬ 3 ∣ k ∧
    ((2 * k * 3 ^ n + 1) * (2 * k * 3 ^ n) - 1).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a242132_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a242132_c2_R1
