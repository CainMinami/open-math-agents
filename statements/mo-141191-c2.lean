-- corrects: mo-141191
import Mathlib

/-!
# Intrinsic Urysohn inequality for a finite union of sections

MathOverflow 141191 asks how far Urysohn's inequality extends.
Here we ask whether the same bound holds for the intrinsic d-dimensional
volume of a union of distinct d-dimensional sections. Each linear isometry
identifies a section with a subset of F. Distinct ranges intersect in
lower dimension, so summing their volumes counts the union up to null sets.
The denominator on the right is the Gaussian mean radius in dimension d.
-/

namespace OMA.S_mo_141191_c2

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

theorem main :
    ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]
      (K : Set E) (k : ℕ) (S : Fin k → F →ₗᵢ[ℝ] E),
      0 < Module.finrank ℝ F → 0 < k →
      Function.Injective (fun i => Set.range (S i)) →
      IsCompact K → Convex ℝ K → (0 : E) ∈ interior K →
      (∀ x ∈ K, -x ∈ K) →
      let A := K ∩ ⋃ i, Set.range (S i)
      let d : ℝ := Module.finrank ℝ F
      ((∑ i, (volume (S i ⁻¹' K)).toReal) /
        (volume (Metric.closedBall (0 : F) 1)).toReal) ^ (1 / d) ≤
        (∫ g, sSup ((fun y ↦ ⟪g, y⟫_ℝ) '' A) ∂(stdGaussian E)) /
          (∫ g, ‖g‖ ∂(stdGaussian F)) := by sorry

end OMA.S_mo_141191_c2
