-- corrects: mo-407674
import Mathlib

/-!
MathOverflow 407674. Write the ambient dimension as d + 1.
Smoothness is expressed by local graph charts. A linear projection p gives
coordinates on the boundary with smooth inverse f on an open parameter set.
The scale R and constant C are uniform over all interior points.
-/

open MeasureTheory Metric
open scoped ContDiff

namespace OMA.S_mo_407674_c2

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

def SmoothBoundary {d : ℕ} (Ω : Set (Space d)) : Prop :=
  ∀ z ∈ frontier Ω, ∃ (p : Space d →L[ℝ] (Fin d → ℝ))
    (f : (Fin d → ℝ) → Space d) (U : Set (Space d)) (V : Set (Fin d → ℝ)),
    IsOpen U ∧ z ∈ U ∧ IsOpen V ∧ ContDiffOn ℝ ∞ f V ∧
    (∀ u ∈ V, p (f u) = u) ∧ frontier Ω ∩ U = f '' V

theorem main :
    ∀ (d : ℕ) (Ω : Set (Space d)), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → SmoothBoundary Ω →
      ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ x ∈ Ω,
        let δ := infDist x (frontier Ω)
        0 < δ ∧ δ ≤ R ∧
        IntegrableOn (fun z => (1 : ℝ) / dist x z ^ d) (frontier Ω) μH[(d : ℝ)] ∧
        (∫ z in frontier Ω, (1 : ℝ) / dist x z ^ d ∂μH[(d : ℝ)]) ≤
          C * (1 + Real.log (R / δ)) := by sorry

end OMA.S_mo_407674_c2
