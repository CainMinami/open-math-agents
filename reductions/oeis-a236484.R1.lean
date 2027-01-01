import OMAStatements.S_oeis_a236484

-- Reduction oeis-a236484.R1 of A236484: Primes p with p + 2, prime(p) + 2, prime(prime(p)) + 2, prime(prime(prime(p))) + 2, prime(prime(prime(prime(p)))) + 2 all prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a236484_R1
open OMA.S_oeis_a236484

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (T p) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (T p) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a236484.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a236484_R1
