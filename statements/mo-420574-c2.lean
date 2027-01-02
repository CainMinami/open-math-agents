-- corrects: mo-420574
import Mathlib

namespace OMA.S_mo_420574_c2
open MeasureTheory

/-! https://mathoverflow.net/questions/420574
We ask the reflexivity question for the proposed bilinear derivative, before
any logarithm is taken. The represented measure takes values in the codomain
of the pairing. We use Mathlib's L¹ notion relative to total variation.
For real vector measures bounded range is equivalent to bounded semivariation
(by the positive and negative parts of each scalar projection).
-/

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω]
      (X Y Z : Type)
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z],
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) →
      ∀ (B : X →L[ℝ] Y →L[ℝ] Z) (μ : VectorMeasure Ω Y) (G : VectorMeasure Ω Z),
      (∃ C : ℝ, ∀ E : Set Ω, MeasurableSet E → ‖μ E‖ ≤ C) →
      IsFiniteMeasure G.variation →
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ E : Set Ω, MeasurableSet E → ‖μ E‖ < δ → ‖G E‖ < ε) →
      ∃ g : Ω → X, μ.Integrable g ∧
        ∀ E : Set Ω, MeasurableSet E → G E = (μ.restrict E).integral g B := by sorry

end OMA.S_mo_420574_c2
