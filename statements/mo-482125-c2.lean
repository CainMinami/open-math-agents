-- corrects: mo-482125
import Mathlib

/-!
David Aldous, https://mathoverflow.net/questions/482125

We answer the request for explicit information about the density by quantifying
its spread for every positive parameter. The ODE forces a finite second moment
and variance exactly 1/c. At the endpoint the derivative is taken from the right.
-/

open MeasureTheory Set
namespace OMA.S_mo_482125_c2

theorem main :
    ∀ (c : ℝ), 0 < c → ∀ f : ℝ → ℝ,
      (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f t) →
      IntegrableOn f (Ioi 0) → (∫ t in Ioi 0, f t) = 1 →
      IntegrableOn (fun t => t * f t) (Ioi 0) → (∫ t in Ioi 0, t * f t) = 1 →
      let L := fun θ : ℝ => ∫ t in Ioi 0, Real.exp (-θ * t) * f t
      L 0 = 1 → HasDerivWithinAt L (-1) (Ici 0) 0 →
      (∀ θ : ℝ, 0 < θ →
        L θ ^ 2 - (2 + θ * c) * L θ - c * θ * deriv L θ + 1 = 0) →
      IntegrableOn (fun t => t ^ 2 * f t) (Ioi 0) ∧
      (∫ t in Ioi 0, (t - 1) ^ 2 * f t) = 1 / c := by
  sorry

end OMA.S_mo_482125_c2
