import OMAStatements.S_oeis_a377570

-- Reduction oeis-a377570.R1 of A377570: a(n) = round((H(n) + exp(H(n))*log(H(n)) + sigma(n))/2).
-- Credit: @adavidzh

namespace OMA.R_oeis_a377570_R1
open OMA.S_oeis_a377570

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 0 < k → ∃ m : ℕ, 0 < m ∧
    Set.ncard {n : ℕ | 1 ≤ n ∧ a n = (m : ℤ)} = k

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 0 < k → ∃ m : ℕ, 0 < m ∧
    Set.ncard {n : ℕ | 1 ≤ n ∧ a n = (m : ℤ)} = k

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a377570.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a377570_R1
