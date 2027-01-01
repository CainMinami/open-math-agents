-- corrects: mo-482125-c2
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
Source: https://mathoverflow.net/questions/482125

The second moment in `mo-482125-c2` gives the variance. The full Laplace
transform determines the distribution. For every positive parameter and
every nonnegative transform argument it is the ratio of the confluent
hypergeometric functions `₁F₁(1/c; 1; θ)` and `₁F₁(1+1/c; 1; θ)`.
The series below define these functions with their usual normalization.
The differentiation under the integral uses first-moment domination from
`mo-482125-c2`.
-/

open MeasureTheory Set

namespace OMA.S_mo_482125_c3

noncomputable def kummerCoeff (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (a + n) * kummerCoeff a n / ((n : ℝ) + 1) ^ 2

noncomputable def kummer (a θ : ℝ) : ℝ :=
  ∑' n : ℕ, kummerCoeff a n * θ ^ n

theorem main :
    ∀ (c : ℝ), 0 < c → ∀ f : ℝ → ℝ,
      (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f t) →
      IntegrableOn f (Ioi 0) → (∫ t in Ioi 0, f t) = 1 →
      IntegrableOn (fun t => t * f t) (Ioi 0) → (∫ t in Ioi 0, t * f t) = 1 →
      let L := fun θ : ℝ => ∫ t in Ioi 0, Real.exp (-θ * t) * f t
      L 0 = 1 → HasDerivWithinAt L (-1) (Ici 0) 0 →
      (∀ θ : ℝ, 0 < θ →
        L θ ^ 2 - (2 + θ * c) * L θ - c * θ * deriv L θ + 1 = 0) →
      ∀ θ : ℝ, 0 ≤ θ →
        0 < kummer (1 + 1 / c) θ ∧ L θ = kummer (1 / c) θ / kummer (1 + 1 / c) θ := by
  sorry

end OMA.S_mo_482125_c3
