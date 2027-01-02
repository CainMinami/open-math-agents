import OMAStatements.S_mo_430934_c2

-- Reduction mo-430934-c2.R1 of Variety whose secant variety is a cubic hypersurface
-- Credit: @adavidzh

namespace OMA.R_mo_430934_c2_R1
open OMA.S_mo_430934_c2
open MvPolynomial

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (S : Set (Vec n)), n % 2 = 0 → ProjectiveCone S →
    (CubicSecant S ↔ SingularCubic S ∧ ∃ p ∈ S, p ≠ 0 ∧ FullInnerProjection S p)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (S : Set (Vec n)), n % 2 ≠ 0 → ProjectiveCone S →
    (CubicSecant S ↔ SingularCubic S ∧ ∃ p ∈ S, p ≠ 0 ∧ FullInnerProjection S p)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_430934_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n S
  by_cases hc : n % 2 = 0
  · exact @h1 n S hc
  · exact @h2 n S hc

end OMA.R_mo_430934_c2_R1
