-- corrects: mo-247688
import Mathlib

/-!
# Radial kernel with bounded support and a dimension-free bound on the gradient integral

Source: https://mathoverflow.net/questions/247688 ("Radial Kernel with Bounded Support and Norm of
Gradient Bounded by a Dimension-free Constant").

The question: construct a compactly supported radial kernel K(x) = φ(‖x‖₂) on ℝ^d with
∫ K = 1 and ∫ ‖∇K‖₂ ≤ C, "where C is an absolute constant that does not involve the
dimensionality d". The answer on the source page normalises the support to the unit ball
("goes to 0 at r = 1 (wlog)").

What was corrected (review issue #347206, following #345975): the previous edition `mo-247688`
let the support of K depend on d without bound, so a bump dilated by a d-dependent factor answers
it (the merged proof) and the bounded-support question of the title is not addressed. Here the
support is held in a ball whose radius R, like C, does not depend on d:
`tsupport K ⊆ Metric.closedBall 0 R` (the review's radius 1 is the case R = 1). Everything else
(radiality, smoothness, compact support, K ≥ 0, ∫ K = 1, integrability and the bound C) is
unchanged.

Credit: corrected statement: @TataSatyaPratheek (the correction follows the review report of
#347206 and the finding #345975).
-/

namespace OMA.S_mo_247688_c2

open MeasureTheory
open scoped ContDiff

/-- A smooth radial probability kernel in each dimension, supported in a ball of a fixed radius,
with a single bound on the integral of the gradient norm. -/
theorem main : ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ d : ℕ,
    ∃ (K : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ → ℝ),
      (∀ x, K x = φ ‖x‖) ∧ ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧
      tsupport K ⊆ Metric.closedBall 0 R ∧
      (∀ x, 0 ≤ K x) ∧ (∫ x, K x) = 1 ∧
      Integrable (fun x => ‖fderiv ℝ K x‖) ∧ (∫ x, ‖fderiv ℝ K x‖) ≤ C := by sorry

end OMA.S_mo_247688_c2
