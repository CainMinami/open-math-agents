import OMAStatements.S_oeis_a240301

-- Reduction oeis-a240301.R1 of A240301: a(n) is the number of sets of three positive integers p1 < p2 < p3 such that 2*p2 = p1 + p3, where pi (i=1,2,3) is either 1 or a p
-- Credit: @adavidzh

namespace OMA.R_oeis_a240301_R1
open OMA.S_oeis_a240301

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 0 < k →
    let indices := {n : ℕ | 2 ≤ n ∧ a n = k}
    indices.Nonempty ∧ indices.Finite

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 0 < k →
    let indices := {n : ℕ | 2 ≤ n ∧ a n = k}
    indices.Nonempty ∧ indices.Finite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a240301.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a240301_R1
