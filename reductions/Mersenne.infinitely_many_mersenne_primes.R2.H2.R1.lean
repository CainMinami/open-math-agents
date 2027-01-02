import OMAReductions.R_Mersenne_infinitely_many_mersenne_primes_R2

-- Reduction Mersenne.infinitely_many_mersenne_primes.R2.H2.R1 of step Mersenne.infinitely_many_mersenne_primes.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Mersenne_infinitely_many_mersenne_primes_R2_H2_R1

open Mersenne

/-- First half. -/
def H1 : Prop :=
  { p : ℕ | ((mersenne p).Prime ∧ p % 2 ≠ 0) ∧ p % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { p : ℕ | ((mersenne p).Prime ∧ p % 2 ≠ 0) ∧ p % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    OMA.R_Mersenne_infinitely_many_mersenne_primes_R2.H2 := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_Mersenne_infinitely_many_mersenne_primes_R2_H2_R1
