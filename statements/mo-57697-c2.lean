-- corrects: mo-57697
import Mathlib

/-!
MathOverflow 57697. We allow even power series coefficients in the polynomial
in Y. Evaluation places coefficients on the left. The formal derivative in
direction b is the linear coefficient in the auxiliary variable T of
H(0, a + b T). This works without commutativity or subtraction.
-/

namespace OMA.S_mo_57697_c2

open PowerSeries

noncomputable def jet {R : Type} [Semiring R] (H : Polynomial (PowerSeries R))
    (a b : R) : PowerSeries R :=
  H.eval₂ (C.comp constantCoeff) (C a + C b * X)

/-- A fixed point at degree zero lifts whenever every inhomogeneous
linearized equation is solvable. Neither the fixed point nor the derivative
is required to vanish. -/
theorem main : ∀ (R : Type) [Semiring R] (H : Polynomial (PowerSeries R)) (a : R),
    H.eval₂ constantCoeff a = a →
    (∀ r : R, ∃ b : R, b = r + coeff 1 (jet H a b)) →
    ∃ A : PowerSeries R, constantCoeff A = a ∧ A = H.eval A := by sorry

end OMA.S_mo_57697_c2
