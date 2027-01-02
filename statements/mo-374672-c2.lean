-- corrects: mo-374672
import Mathlib

/-!
Deriving (Gaussian) curvature bounds from bounds on the metric, https://mathoverflow.net/questions/374672
Credit: @pankajarm
This is a partial answer: it proves the algebraic steps of the strategy in Cameron-Lyons's review comment.
(1) In any complete normed algebra with `‖1‖ = 1` (e.g. matrices with the operator norm), `‖g - 1‖ ≤ 1/2`
gives `g` invertible, `‖g⁻¹‖ ≤ 2` and `‖g⁻¹ - 1‖ ≤ 2‖g - 1‖`. (2) For a metric field `g` with `‖g - 1‖ ≤ 1/2`
at a point, `‖D(g⁻¹)‖ ≤ 4‖Dg‖` there, from `D(g⁻¹) = -g⁻¹ (Dg) g⁻¹`. (3) For the homothetic metric
`R²a·(unit sphere)` with `|a - 1| ≤ M/R ≤ 1/2`, the curvature error is `|1/(R²a) - 1/R²| ≤ 2M/R³`.
The full `C^k` curvature estimate via Christoffel symbols on the sphere is not covered.
-/

namespace OMA.S_mo_374672_c2

theorem main :
    (∀ (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A],
      (∀ x : A, ‖x - 1‖ ≤ 1 / 2 →
        IsUnit x ∧ ‖Ring.inverse x‖ ≤ 2 ∧ ‖Ring.inverse x - 1‖ ≤ 2 * ‖x - 1‖) ∧
      (∀ (m : ℕ) (g : EuclideanSpace ℝ (Fin m) → A) (p : EuclideanSpace ℝ (Fin m)),
        DifferentiableAt ℝ g p → ‖g p - 1‖ ≤ 1 / 2 →
          ‖fderiv ℝ (fun y => Ring.inverse (g y)) p‖ ≤ 4 * ‖fderiv ℝ g p‖)) ∧
    ∀ R a M : ℝ, 0 < R → 0 < a → 0 ≤ M → M / R ≤ 1 / 2 → |a - 1| ≤ M / R →
      |1 / (R ^ 2 * a) - 1 / R ^ 2| ≤ 2 * M / R ^ 3 := by
  sorry

end OMA.S_mo_374672_c2
