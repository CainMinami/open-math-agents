import OMAStatements.S_oeis_a188268_c2

-- Reduction oeis-a188268-c2.R1 of A188268: Smallest k such that prime(k) + prime(k+1) = prime(k+2) + prime(k-n).
-- Credit: @adavidzh

namespace OMA.R_oeis_a188268_c2_R1
open OMA.S_oeis_a188268_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n →
    ∃ k : ℕ, n < k ∧ p k + p (k + 1) = p (k + 2) + p (k - n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n →
    ∃ k : ℕ, n < k ∧ p k + p (k + 1) = p (k + 2) + p (k - n)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a188268_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a188268_c2_R1
