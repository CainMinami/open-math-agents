-- corrects: mo-204422
import Mathlib

/-!
# Poincaré inequality for the measure of Brownian paths

Source https://mathoverflow.net/questions/204422

We use the centered Gaussian characterization of Wiener measure on the space
of continuous paths. Its covariance kernel is min(s,t), so increments on
disjoint intervals are independent and an increment from s to t has variance
t - s. The measure is supported on paths starting at zero.

As suggested by Nate Eldredge, the observable must have mean zero. We require
integrability for the mean and allow both integrals of squares to be infinite.
The derivative is taken on the ambient real L² space.
-/

namespace OMA.S_mo_204422_c2

open MeasureTheory ProbabilityTheory
open scoped ENNReal

abbrev WienerPath := C(unitInterval, ℝ)

scoped instance : MeasurableSpace WienerPath := borel WienerPath
scoped instance : BorelSpace WienerPath := ⟨rfl⟩

noncomputable abbrev H := Lp ℝ 2 (volume : Measure unitInterval)

noncomputable def pathL2 : WienerPath →L[ℝ] H :=
  ContinuousMap.toLp 2 (volume : Measure unitInterval) ℝ

theorem main : ∀ (μ : Measure WienerPath) [IsGaussian μ],
    (∫ w : WienerPath, w ∂μ) = 0 →
    (∀ᵐ w ∂μ, w 0 = 0) →
    (∀ s t : unitInterval, (∫ w, w s * w t ∂μ) = min (s : ℝ) (t : ℝ)) →
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧
      ∀ F : H → ℝ, Differentiable ℝ F →
        Integrable (fun w => F (pathL2 w)) μ →
        (∫ w, F (pathL2 w) ∂μ) = 0 →
        (∫⁻ w, ENNReal.ofReal (F (pathL2 w) ^ 2) ∂μ) ≤
          C * ∫⁻ w, ENNReal.ofReal (‖fderiv ℝ F (pathL2 w)‖ ^ 2) ∂μ := by
  sorry

end OMA.S_mo_204422_c2
