-- corrects: mo-281476
import Mathlib

/-!
MathOverflow 281476. Uniformity is invariance against continuous test functions
under every orthogonal transformation. The variance bound complements the
exponential estimate in the question, improving it near full dimension.
At dimension zero Lean's real division by zero gives a zero error term.
-/
namespace OMA.S_mo_281476_c2
open MeasureTheory Module

theorem main : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure μ],
    (∀ (T : E ≃ₗᵢ[ℝ] E) (f : E → ℝ), Continuous f →
      (∫ x : Metric.sphere (0 : E) 1, f (T x.val) ∂μ) = ∫ x : Metric.sphere (0 : E) 1, f x.val ∂μ) →
    ∀ (V : Submodule ℝ E) (ε : ℝ), 0 < ε →
    let D : ℝ := finrank ℝ E
    let m : ℝ := finrank ℝ V
    1 - 2 * (D - m) / (m * (D + 2) * ε^2) ≤
      μ.real {x : Metric.sphere (0 : E) 1 | (1 - ε) * Real.sqrt (m / D) ≤ ‖V.starProjection x.val‖ ∧
        ‖V.starProjection x.val‖ ≤ (1 + ε) * Real.sqrt (m / D)} := by sorry

end OMA.S_mo_281476_c2
