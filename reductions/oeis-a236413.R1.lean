import OMAStatements.S_oeis_a236413

-- Reduction oeis-a236413.R1 of A236413: Positive integers m with p(m)^2 + q(m)^2 prime, where p(.) is the partition function (A000041) and q(.) is the strict partition fu
-- Credit: @adavidzh

namespace OMA.R_oeis_a236413_R1
open OMA.S_oeis_a236413

/-- First half. -/
def H1 : Prop :=
  { m : ℕ | (0 < m ∧ (partitionNumber m ^ 2 + strictPartitionNumber m ^ 2).Prime) ∧ m % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { m : ℕ | (0 < m ∧ (partitionNumber m ^ 2 + strictPartitionNumber m ^ 2).Prime) ∧ m % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a236413.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a236413_R1
