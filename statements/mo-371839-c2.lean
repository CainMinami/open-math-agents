-- corrects: mo-371839
import Mathlib

/-!
Etale maps from smooth affinoids to balls, https://mathoverflow.net/questions/371839
Credit: @pankajarm

Background result on the algebraic analogue asked in the comments (Jérôme Poineau), over the field ℝ. `main` proves that
for every differentiable f : ℝ² → ℝ, in particular every polynomial, the derivative of f along the unit circle, at a
point (x, y) the value of df on the tangent vector (-y, x), vanishes at some point with x² + y² = 1. For polynomial f this
means f restricted to the smooth affine curve x² + y² = 1 is not étale there, so that curve has no étale map to the
affine line. The rigid-analytic question over nonarchimedean fields is not covered.
-/

namespace OMA.S_mo_371839_c2

theorem main : ∀ f : ℝ × ℝ → ℝ, Differentiable ℝ f →
    ∃ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 1 ∧ fderiv ℝ f p (-p.2, p.1) = 0 := by sorry

end OMA.S_mo_371839_c2
