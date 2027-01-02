import OMAStatements.S_oeis_a211204

-- Reduction oeis-a211204.R3 of A211204: a(1) = 2; for n > 1, a(n) > a(n-1) is the smallest prime for which the set {a(1), a(2), ..., a(n)} lacks at least one residue modu
-- Credit: @adavidzh

namespace OMA.R_oeis_a211204_R3
open OMA.S_oeis_a211204

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (2 ≤ n ∧ a n = a (n - 1) + 6) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (2 ≤ n ∧ a n = a (n - 1) + 6) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a211204.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a211204_R3
