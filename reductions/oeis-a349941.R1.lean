import OMAStatements.S_oeis_a349941

-- Reduction oeis-a349941.R1 of A349941: Terms of A349937 that are not divisible by 3: numbers k > 1 not divisible by 2 or 3 such that A309906(k-1) < A309906(k) > A309906(
-- Credit: @adavidzh

namespace OMA.R_oeis_a349941_R1
open OMA.S_oeis_a349941

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 1 < k → ¬ 2 ∣ k → ¬ 3 ∣ k →
      (b (k - 1) < b k ∧ b (k + 1) < b k ↔ L (k - 1) < L k ∧ L (k + 1) < L k)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 1 < k → ¬ 2 ∣ k → ¬ 3 ∣ k →
      (b (k - 1) < b k ∧ b (k + 1) < b k ↔ L (k - 1) < L k ∧ L (k + 1) < L k)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a349941.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a349941_R1
