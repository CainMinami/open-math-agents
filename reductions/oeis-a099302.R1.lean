import OMAStatements.S_oeis_a099302

-- Reduction oeis-a099302.R1 of A099302: Number of integer solutions to x' = n, where x' is the arithmetic derivative of x.
-- Credit: @adavidzh

namespace OMA.R_oeis_a099302_R1
open OMA.S_oeis_a099302

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → {n : ℕ | Even n ∧ Set.encard {x : ℕ | arithDeriv x = n} = (k : ℕ∞)}.Finite

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → {n : ℕ | Even n ∧ Set.encard {x : ℕ | arithDeriv x = n} = (k : ℕ∞)}.Finite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a099302.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a099302_R1
