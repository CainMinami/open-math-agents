-- corrects: mo-185665-c2
import Mathlib

/-!
MathOverflow 185665: Differential equation related to the Schwarzschild metric.

Source: https://mathoverflow.net/questions/185665
(arXiv:1308.0394, Landau-Lifshitz formulation of the Schwarzschild metric).

We study the second-order nonlinear ODE
  W''(r) - W'(r) / r = (C / W(r)^2) * W'(r)
on an exterior interval (R, ∞) (with R ≥ 0) under the asymptotic boundary condition
W(r) / r^2 → 1 as r → ∞ (corresponding to β(r) → 1 in Eq. (24) of arXiv:1308.0394).

Correction of mo-185665-c2:
The previous edition mo-185665-c2 constructed only the single particular solution
corresponding to a = 0 (having W(r) - r^2 → 0, the flat-space M = 0 limit),
omitting the full one-parameter family of solutions with W(r) = r^2 + a + 2C/(3r) + o(r^-1)
(including all positive-mass Schwarzschild solutions a = -M^2 < 0 and all a > 0),
as well as any classification or uniqueness statement.

This edition states the complete resolution for every real constant C:
1. Existence of the full one-parameter family: for every real parameter a,
   there is a strictly positive exterior solution W given by the explicit elementary
   parametric equations r = paramR C a (t r) and W r = paramW C a (t r) (generalizing
   the a = 0 parametric curve of mo-185665-c2), satisfying W(r) - r^2 → a and
   r * (W(r) - r^2 - a) → 2 * C / 3 as r → ∞.
2. Complete classification: every exterior solution with W(r) / r^2 → 1 is strictly
   positive on (R, ∞), satisfies the exact first integral
   W r * W' r / (2 * r) - ((W' r + C / W r) / 2)^2 = a for a unique constant a,
   obeys W(r) - r^2 → a and r * (W(r) - r^2 - a) → 2 * C / 3, and eventually satisfies
   the parametric equations with t(r) = (W'(r) + C / W(r)) / 2.
3. Global uniqueness: any two exterior solutions on (R, ∞) with the same asymptotic
   constant a coincide everywhere on (R, ∞).
-/

open Filter
open scoped Topology

namespace OMA.S_mo_185665_c3

/-- Classical exterior solution of `W'' - W'/r = (C / W^2) * W'` on `(R, ∞)` with
`W(r) / r^2 → 1` as `r → ∞`. -/
def IsExteriorSolution (C R : ℝ) (W : ℝ → ℝ) : Prop :=
  0 ≤ R ∧
  (∀ r > R, W r ≠ 0 ∧ DifferentiableAt ℝ W r ∧ DifferentiableAt ℝ (deriv W) r ∧
    deriv (deriv W) r - deriv W r / r = C / W r ^ 2 * deriv W r) ∧
  Tendsto (fun r => W r / r ^ 2) atTop (𝓝 1)

/-- Elementary antiderivative `F_a(t) = -(1/2) ∫_t^∞ ds / (s^2 (s^2 + a))` defined
for `t > 0` with `t^2 + a > 0`. -/
noncomputable def paramF (a t : ℝ) : ℝ :=
  if 0 < a then
    (Real.arctan (Real.sqrt a / t) / Real.sqrt a - 1 / t) / (2 * a)
  else if a < 0 then
    (Real.log ((t + Real.sqrt (-a)) / (t - Real.sqrt (-a))) / (2 * Real.sqrt (-a)) - 1 / t) /
      (2 * a)
  else
    -1 / (6 * t ^ 3)

/-- Parametric radial coordinate `r(t) = t * (1 + C * F_a(t))`. -/
noncomputable def paramR (C a t : ℝ) : ℝ :=
  t * (1 + C * paramF a t)

/-- Parametric solution value `W(t) = (t^2 + a) * (1 + C * F_a(t)) + C / (2 * t)`. -/
noncomputable def paramW (C a t : ℝ) : ℝ :=
  (t ^ 2 + a) * (1 + C * paramF a t) + C / (2 * t)

/-- Complete solution, explicit elementary parametrization, classification, and uniqueness
for the ODE `W'' - W'/r = (C / W^2) * W'` with `W(r) / r^2 → 1` as `r → ∞`. -/
theorem main : ∀ C : ℝ,
    (∀ a : ℝ, ∃ (R : ℝ) (W t : ℝ → ℝ),
      0 < R ∧ IsExteriorSolution C R W ∧ Tendsto t atTop atTop ∧
      (∀ r > R, 0 < W r ∧ 0 < t r ∧ 0 < t r ^ 2 + a ∧
        r = paramR C a (t r) ∧ W r = paramW C a (t r)) ∧
      Tendsto (fun r => W r - r ^ 2) atTop (𝓝 a) ∧
      Tendsto (fun r => r * (W r - r ^ 2 - a)) atTop (𝓝 (2 * C / 3))) ∧
    (∀ (R : ℝ) (W : ℝ → ℝ), IsExteriorSolution C R W →
      ∃! a : ℝ,
        (∀ r > R, 0 < W r ∧
          W r * deriv W r / (2 * r) - ((deriv W r + C / W r) / 2) ^ 2 = a) ∧
        Tendsto (fun r => W r - r ^ 2) atTop (𝓝 a) ∧
        Tendsto (fun r => r * (W r - r ^ 2 - a)) atTop (𝓝 (2 * C / 3)) ∧
        ∃ R₁ ≥ R, ∀ r > R₁,
          let t := (deriv W r + C / W r) / 2
          0 < t ∧ 0 < t ^ 2 + a ∧ r = paramR C a t ∧ W r = paramW C a t) ∧
    (∀ (R a : ℝ) (W₁ W₂ : ℝ → ℝ),
      IsExteriorSolution C R W₁ → IsExteriorSolution C R W₂ →
      Tendsto (fun r => W₁ r - r ^ 2) atTop (𝓝 a) →
      Tendsto (fun r => W₂ r - r ^ 2) atTop (𝓝 a) →
      ∀ r > R, W₁ r = W₂ r) := by
  sorry

end OMA.S_mo_185665_c3
