import OMAStatements.S_oeis_a344072_c2

-- Reduction oeis-a344072-c2.R1 of A344072: Smallest even fundamental discriminant k such that h(-k) = 2n, where h(D) is the class number of the quadratic field with discrimi
-- Credit: @adavidzh

namespace OMA.R_oeis_a344072_c2_R1
open OMA.S_oeis_a344072_c2
open Polynomial
open Classical in

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → 0 < a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → 0 < a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a344072_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a344072_c2_R1
