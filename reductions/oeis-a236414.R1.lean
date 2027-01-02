import OMAStatements.S_oeis_a236414

-- Reduction oeis-a236414.R1 of A236414: Primes of the form p(m)^2 + q(m)^2 with m > 0, where p(.) is the partition function (A000041) and q(.) is the strict partition fun
-- Credit: @adavidzh

namespace OMA.R_oeis_a236414_R1
open OMA.S_oeis_a236414

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (T p) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (T p) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a236414.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a236414_R1
