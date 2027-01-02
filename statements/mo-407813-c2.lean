-- corrects: mo-407813
import Mathlib

/-!
Explicit solution for a simple SDE?, https://mathoverflow.net/questions/407813
Credit: @pankajarm
For `dX = (1 - X^2) dB`, `X_0 = x ∈ (-1,1)`, `main` gives an explicit transition density `p t x z` on `(-1,1)` and
proves, for `t > 0`: (1) `p` solves the backward Kolmogorov equation `∂_t p = (1/2) (1 - x^2)^2 ∂_xx p` of the SDE;
(2) `p t x` is a probability density with mean `x`; (3) it is the law of `tanh (artanh x + ε t + √t Z)` with `Z`
standard normal and an independent sign `ε = ±1` of probabilities `(1 ± x)/2`; (4) as `t → 0+` this law converges
weakly to the point mass at `x`, and as `t → ∞` to the law on `{1, -1}` with weights `(1 ± x)/2`.
This is a partial answer, about one-dimensional laws: stochastic integrals, the identification of `p` with the law of
the solution `X_t` of the SDE, and a pathwise formula (the time change in Thomas Kojar's answer) are not covered.
-/

open Real Set Filter Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction

namespace OMA.S_mo_407813_c2

/-- The explicit transition density from `x` to `z` in time `t`. -/
noncomputable def p (t x z : ℝ) : ℝ :=
  (√(2 * π * t))⁻¹ * exp (-t / 2) * (√(1 - x ^ 2) / ((1 - z ^ 2) * √(1 - z ^ 2))) *
    exp (-(artanh z - artanh x) ^ 2 / (2 * t))

theorem main :
    (∀ z ∈ Ioo (-1 : ℝ) 1, ∀ t > 0, ∃ p₁ p₂ : ℝ → ℝ, ∀ x ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun x => p t x z) (p₁ x) x ∧ HasDerivAt p₁ (p₂ x) x ∧
      HasDerivAt (fun s => p s x z) ((1 - x ^ 2) ^ 2 / 2 * p₂ x) t) ∧
    (∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t > 0,
      (∀ z ∈ Ioo (-1 : ℝ) 1, 0 < p t x z) ∧
      ∫ z in Ioo (-1 : ℝ) 1, p t x z = 1 ∧ ∫ z in Ioo (-1 : ℝ) 1, z * p t x z = x) ∧
    (∀ x ∈ Ioo (-1 : ℝ) 1, ∀ f : ℝ →ᵇ ℝ,
      (∀ t > 0, ∫ z in Ioo (-1 : ℝ) 1, f z * p t x z =
        (1 + x) / 2 * ∫ r, f (tanh (artanh x + t + √t * r)) ∂gaussianReal 0 1 +
        (1 - x) / 2 * ∫ r, f (tanh (artanh x - t + √t * r)) ∂gaussianReal 0 1) ∧
      Tendsto (fun t => ∫ z in Ioo (-1 : ℝ) 1, f z * p t x z) (𝓝[>] 0) (𝓝 (f x)) ∧
      Tendsto (fun t => ∫ z in Ioo (-1 : ℝ) 1, f z * p t x z) atTop
        (𝓝 ((1 + x) / 2 * f 1 + (1 - x) / 2 * f (-1)))) := by sorry

end OMA.S_mo_407813_c2
