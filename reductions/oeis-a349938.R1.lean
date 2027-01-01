import OMAStatements.S_oeis_a349938

-- Reduction oeis-a349938.R1 of A349938: Odd numbers k > 1 such that A309906(k-1) < A309906(k) > A309906(k+1) < A309906(k+2) > A309906(k+3).
-- Credit: @adavidzh

namespace OMA.R_oeis_a349938_R1
open OMA.S_oeis_a349938

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 1 < k → Odd k →
    (twoPeaks predictedCount k ↔ twoPeaks primeLiminf k)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 1 < k → Odd k →
    (twoPeaks predictedCount k ↔ twoPeaks primeLiminf k)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a349938.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a349938_R1
