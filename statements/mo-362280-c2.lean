-- corrects: mo-362280
import Mathlib

namespace OMA.S_mo_362280_c2

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator Matrix

/-- Gram matrices of rectangular real data with a joint density, including
Gaussian sample Gram matrices. No independence of the entries is needed.
The norm is the largest singular value. -/
theorem main : ∀ (m n : ℕ) [NeZero m] [NeZero n],
    letI : MeasurableSpace (Matrix (Fin m) (Fin n) ℝ) := borel _
    letI : BorelSpace (Matrix (Fin m) (Fin n) ℝ) := ⟨rfl⟩
    ∀ (μ : Measure (Matrix (Fin m) (Fin n) ℝ)) [IsProbabilityMeasure μ],
    μ ≪ Measure.addHaar →
    Integrable (fun W => ‖W‖ ^ 2) μ →
    (∀ W : Matrix (Fin m) (Fin n) ℝ, (Wᴴ * W).PosSemidef) ∧
    Integrable (fun W => ‖Wᴴ * W‖) μ ∧
    ∀ δ : ℝ, δ ∈ Set.Ioo 0 1 → ∃ θ : ℝ, 0 < θ ∧
      1 - δ < μ.real {W | θ < |‖Wᴴ * W‖ - ∫ V, ‖Vᴴ * V‖ ∂μ|} := by
  sorry

end OMA.S_mo_362280_c2
