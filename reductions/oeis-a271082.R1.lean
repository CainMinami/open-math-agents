import OMAStatements.S_oeis_a271082

-- Reduction oeis-a271082.R1 of A271082: Triangle read by rows, the coefficients of the (3x+1)-polynomials.
-- Credit: @adavidzh

namespace OMA.R_oeis_a271082_R1
open OMA.S_oeis_a271082

/-- First half. -/
def H1 : Prop :=
  ∀ (x : ℕ), x % 2 = 0 → 0 < x → x % 2 = 1 →
    ∃ es : List ℕ, IsExponentTrail x es ∧
      evalHighToLow (coefficientsFromTrail x es) 3 = 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (x : ℕ), x % 2 ≠ 0 → 0 < x → x % 2 = 1 →
    ∃ es : List ℕ, IsExponentTrail x es ∧
      evalHighToLow (coefficientsFromTrail x es) 3 = 0

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a271082.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro x
  by_cases hc : x % 2 = 0
  · exact @h1 x hc
  · exact @h2 x hc

end OMA.R_oeis_a271082_R1
