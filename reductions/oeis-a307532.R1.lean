import OMAStatements.S_oeis_a307532

-- Reduction oeis-a307532.R1 of A307532: a(n) is the smallest k > 2^(2^n)+1 such that 2^(k-1) == 1 (mod (2^(2^n)-1)*k).
-- Credit: @adavidzh

namespace OMA.R_oeis_a307532_R1
open OMA.S_oeis_a307532

/-- First half. -/
def H1 : Prop :=
  ∀ (n k : ℕ), n % 2 = 0 → IsLeast {k : ℕ | 2 ^ (2 ^ n) + 1 < k ∧ (2 ^ (2 ^ n) - 1) * k ∣ 2 ^ (k - 1) - 1} k →
      Nat.Prime k

/-- Second half. -/
def H2 : Prop :=
  ∀ (n k : ℕ), n % 2 ≠ 0 → IsLeast {k : ℕ | 2 ^ (2 ^ n) + 1 < k ∧ (2 ^ (2 ^ n) - 1) * k ∣ 2 ^ (k - 1) - 1} k →
      Nat.Prime k

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a307532.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n k
  by_cases hc : n % 2 = 0
  · exact @h1 n k hc
  · exact @h2 n k hc

end OMA.R_oeis_a307532_R1
