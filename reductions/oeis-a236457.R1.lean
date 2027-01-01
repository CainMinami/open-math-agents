import OMAStatements.S_oeis_a236457

-- Reduction oeis-a236457.R1 of A236457: Primes p with q = p + 2 and prime(q) + 2 both prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a236457_R1
open OMA.S_oeis_a236457

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | (p.Prime ∧ (p + 2).Prime ∧ (prime (p + 2) + 2).Prime) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | (p.Prime ∧ (p + 2).Prime ∧ (prime (p + 2) + 2).Prime) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a236457.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a236457_R1
