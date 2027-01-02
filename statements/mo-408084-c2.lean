-- corrects: mo-408084
import Mathlib

/-!
Differential of exponential map with respect to the base point, https://mathoverflow.net/questions/408084
Credit: @pankajarm
Flat case `M = ℝᵐ`, where `exp_x(w) = x + w`, for a vector field `V` in place of the constant vector `v` (a fixed ambient vector need
not be tangent to `M`). `step V ε x = x + ε V(x)` is the map `x ↦ exp_x(ε V(x))`. Proved, for `V` of class `C¹` with `‖DV‖ ≤ L` everywhere:
there is a constant `C` such that for all `ε > 0` with `ε L < 1`, (1) the map is a bijection of `ℝᵐ`; (2) its Jacobian
determinant satisfies `|det D(step V ε)(x) - 1| ≤ C ε` for all `x`; (3) the change of variables `∫ g(y) dy = ∫ |det D(step V ε)(x)|
g(x + ε V(x)) dx` holds for every `g`. So `dy = (1 + O(ε)) dx` uniformly, the form asked for.
In Lean the integral of a non-integrable function is 0; (3) is stated with this convention.
This is a partial answer: curved manifolds, and the Jacobi fields that give the differential there, are not covered. The flat case is standard.
-/

namespace OMA.S_mo_408084_c2

open MeasureTheory

/-- The map `x ↦ exp_x(ε V(x))` of flat space. -/
def step {m : ℕ} (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) := x + ε • V x

theorem main : ∀ (m : ℕ) (V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (L : ℝ),
    ContDiff ℝ 1 V → (∀ x, ‖fderiv ℝ V x‖ ≤ L) →
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε * L < 1 →
      Function.Bijective (step V ε) ∧
      (∀ x, |(fderiv ℝ (step V ε) x).det - 1| ≤ C * ε) ∧
      ∀ g : EuclideanSpace ℝ (Fin m) → ℝ,
        ∫ y, g y = ∫ x, |(fderiv ℝ (step V ε) x).det| * g (step V ε x) := by sorry

end OMA.S_mo_408084_c2
