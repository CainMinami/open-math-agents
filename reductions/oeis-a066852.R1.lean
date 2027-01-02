import OMAStatements.S_oeis_a066852

-- Reduction oeis-a066852.R1 of A066852: Odd values arising in A066820.
-- Credit: @adavidzh

namespace OMA.R_oeis_a066852_R1
open OMA.S_oeis_a066852

/-- First half. -/
def H1 : Prop :=
  { v : ℕ | (Odd v ∧ ∃ n : ℕ, 0 < n ∧ n * v = Nat.totient (n ^ 2 + 1)) ∧ v % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { v : ℕ | (Odd v ∧ ∃ n : ℕ, 0 < n ∧ n * v = Nat.totient (n ^ 2 + 1)) ∧ v % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a066852.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a066852_R1
