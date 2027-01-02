import OMAStatements.S_oeis_a390839

-- Reduction oeis-a390839.R1 of A390839: a(n) = Product_{k=1..n} (prime(k) + 1)/A001223(k), where A001223 lists the prime gaps, rounded to the nearest integer if necessary
-- Credit: @adavidzh

namespace OMA.R_oeis_a390839_R1
open OMA.S_oeis_a390839
open scoped BigOperators

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → ∃ z : ℤ, primeGapProduct n = (z : ℚ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → ∃ z : ℤ, primeGapProduct n = (z : ℚ)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a390839.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a390839_R1
