import OMAStatements.S_oeis_a155973

-- Reduction oeis-a155973.R1 of A155973: Smallest x such that prime(2n)x^(2n-1) + prime(2n-1)x^(2n-2) + prime(2n-2)x^(2n-3) +...+ prime(2)x^1 + 2x^0 evaluates to an odd pr
-- Credit: @adavidzh

namespace OMA.R_oeis_a155973_R1
open OMA.S_oeis_a155973

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (1 ≤ n ∧ a n = 1) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (1 ≤ n ∧ a n = 1) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a155973.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a155973_R1
