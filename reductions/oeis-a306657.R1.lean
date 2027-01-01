import OMAStatements.S_oeis_a306657

-- Reduction oeis-a306657.R1 of A306657: Least primary Carmichael number (A324316) with n prime factors, or -1 if no such number exists.
-- Credit: @adavidzh

namespace OMA.R_oeis_a306657_R1
open OMA.S_oeis_a306657

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | (3 ≤ k ∧ ∃ m : ℕ, IsPrimary m ∧ m.primeFactors.card = k) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | (3 ≤ k ∧ ∃ m : ℕ, IsPrimary m ∧ m.primeFactors.card = k) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a306657.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a306657_R1
