-- corrects: mo-335876
import Mathlib

/-!
# Directional derivatives at a local minimum in a normed space (MO 335876)

Source: https://mathoverflow.net/questions/335876
Credit: @yhay81

The parent statement `mo-335876` defined `hasDirectionalDerivative` as the one-sided right
directional derivative along `𝓝[>] 0`, yet asserted `L = 0` at every local minimum. That
was trivially refuted in 2 lines by `f = abs` at `x = 0`, where the right directional
derivative is `1 > 0`.

This corrected edition states both the one-sided and two-sided Fermat conditions for any
real normed space `E`, any `f : E → ℝ`, and any local minimum `x` of `f`:
1. One-sided right directional derivative (`𝓝[>] 0`): `hasRightDirectionalDerivative f x v L → 0 ≤ L`.
2. Two-sided directional derivative (`𝓝[≠] 0`): `hasTwoSidedDirectionalDerivative f x v L → L = 0`.

Not covered: second-order directional derivative conditions or infinite-dimensional
Fréchet vs. Gâteaux differentiability counterexamples.
-/

namespace OMA.S_mo_335876_c2

open Filter Set Topology

/-- One-sided right directional derivative of `f` at `x` in direction `v`. -/
def hasRightDirectionalDerivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x v : E) (L : ℝ) : Prop :=
  Tendsto (fun t : ℝ => (f (x + t • v) - f x) / t) (𝓝[>] 0) (𝓝 L)

/-- Two-sided directional derivative of `f` at `x` in direction `v`. -/
def hasTwoSidedDirectionalDerivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x v : E) (L : ℝ) : Prop :=
  Tendsto (fun t : ℝ => (f (x + t • v) - f x) / t) (𝓝[≠] 0) (𝓝 L)

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → ℝ) (x : E), IsLocalMin f x →
      ∀ (v : E) (L : ℝ),
        (hasRightDirectionalDerivative f x v L → 0 ≤ L) ∧
        (hasTwoSidedDirectionalDerivative f x v L → L = 0) := by
  sorry

end OMA.S_mo_335876_c2
