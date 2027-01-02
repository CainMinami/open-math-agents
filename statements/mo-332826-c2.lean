-- corrects: mo-332826
import Mathlib

namespace OMA.S_mo_332826_c2

abbrev E := EuclideanSpace ℝ (Fin 3)

/-! We represent a C² scalar field by its C¹ gradient and explicitly
record the symmetry of its Hessian (Clairaut's theorem). Harmonicity
is zero trace in the standard orthonormal basis. -/
def IsGradient (f : E → ℝ) (F : E → E) : Prop :=
  ContDiff ℝ 1 F ∧
  (∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) ∧
  ∀ x u v, inner ℝ (fderiv ℝ F x u) v = inner ℝ u (fderiv ℝ F x v)

/-- For every harmonic field on ℝ³, does a nonconstant C² partner exist?
The cross product vanishes automatically at critical points. -/
theorem main : ∀ (f : E → ℝ) (F : E → E), IsGradient f F →
    (∀ x, ∑ i : Fin 3, inner ℝ (fderiv ℝ F x (EuclideanSpace.single i 1))
      (EuclideanSpace.single i 1) = 0) →
    ∃ (g : E → ℝ) (G : E → E), IsGradient g G ∧ (∃ x y, g x ≠ g y) ∧
      ∀ x, inner ℝ (F x) (G x) = 0 ∧
        (F x = 0 ∨ ∃ a : ℝ, VectorField.lieBracket ℝ F G x = a • F x) := by sorry

end OMA.S_mo_332826_c2
