import OMAStatements.S_oeis_a226302_c2

-- Reduction oeis-a226302-c2.R1 of A226302: a(n) = Pn(-1), where Pn(x) is a certain polynomial arising in the enumeration of tatami mat coverings.
-- Credit: @adavidzh

namespace OMA.R_oeis_a226302_c2_R1
open OMA.S_oeis_a226302_c2
open Polynomial Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 7 ≤ n →
    (-(n : ℤ) + 2) * a n + (-(n : ℤ) + 2) * a (n - 1)
      + 2 * (3 * (n : ℤ) - 11) * a (n - 2) + 2 * (3 * (n : ℤ) - 14) * a (n - 3)
      + 4 * (-2 * (n : ℤ) + 9) * a (n - 4) + 8 * (-(n : ℤ) + 6) * a (n - 5) = 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 7 ≤ n →
    (-(n : ℤ) + 2) * a n + (-(n : ℤ) + 2) * a (n - 1)
      + 2 * (3 * (n : ℤ) - 11) * a (n - 2) + 2 * (3 * (n : ℤ) - 14) * a (n - 3)
      + 4 * (-2 * (n : ℤ) + 9) * a (n - 4) + 8 * (-(n : ℤ) + 6) * a (n - 5) = 0

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a226302_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a226302_c2_R1
