import OMAStatements.S_oeis_a271725

-- Reduction oeis-a271725.R1 of A271725: T(n,k) is an array read by rows, with n > 0 and k=1..4, where row n gives four prime numbers in increasing order with locations in
-- Credit: @adavidzh

namespace OMA.R_oeis_a271725_R1
open OMA.S_oeis_a271725

/-- First half. -/
def H1 : Prop :=
  { m : ℕ | (2 ≤ m ∧ ∀ i : Fin 4, Nat.Prime (corners m i)) ∧ m % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { m : ℕ | (2 ≤ m ∧ ∀ i : Fin 4, Nat.Prime (corners m i)) ∧ m % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a271725.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a271725_R1
