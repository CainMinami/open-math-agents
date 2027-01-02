-- corrects: mo-237986
import Mathlib

/-!
Smoothness of the value function of an SDE with discontinuous coefficients,
https://mathoverflow.net/questions/237986
Credit: @pankajarm
Partial answer. Take dX = m dt + dB with a CONSTANT drift m and a CONSTANT discount rate c > 0, so X_t = x + m t + B_t with B
a Brownian motion, and let f be any bounded measurable function, possibly discontinuous. For the actual value function
v(x) = E[ integral_0^infinity exp(-c t) f(X_t) dt ] it is proved that v is continuously differentiable on the whole line, with
|v'| <= C sqrt(pi / c) when |f| <= C. This cannot be improved to twice differentiable: for m = 0 and f the indicator of
(0, infinity), the derivative v' is not differentiable at 0.
Not covered: drift mu(x) or discount r(x) depending on the position. B is assumed jointly measurable in (t, omega).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_237986_c2

/-- `v(x) = E[∫₀^∞ exp (-c t) f (x + m t + B_t) dt]`. -/
noncomputable def value {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (c m : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t)) * f (x + m * t + B t.toNNReal ω)) ∂P

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → Measurable (fun p : ℝ≥0 × Ω => B p.1 p.2) →
    ∀ c : ℝ, 0 < c →
    (∀ (m : ℝ) (f : ℝ → ℝ) (C : ℝ), Measurable f → (∀ y, |f y| ≤ C) →
      ContDiff ℝ 1 (value P B c m f) ∧
      ∀ x, |deriv (value P B c m f) x| ≤ C * Real.sqrt (Real.pi / c)) ∧
    ¬ DifferentiableAt ℝ (deriv (value P B c 0 (Set.indicator (Set.Ioi 0) 1))) 0 := by sorry

end OMA.S_mo_237986_c2
