import OMAStatements.S_oeis_a056636_c2

-- Reduction oeis-a056636-c2.R1 of A056636: Conjecturally largest even integer which is the sum of two primes in at most n ways.
-- Credit: @adavidzh

namespace OMA.R_oeis_a056636_c2_R1
open OMA.S_oeis_a056636_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → {m : ℕ | Even m ∧ r m ≤ n}.Finite

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → {m : ℕ | Even m ∧ r m ≤ n}.Finite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a056636_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a056636_c2_R1
