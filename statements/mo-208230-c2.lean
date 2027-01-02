-- corrects: mo-208230
import Mathlib

/-!
https://mathoverflow.net/questions/208230
The question allows arbitrary subsets and tests strict interior on the sphere.
Area is two-dimensional Hausdorff measure in the induced metric. Removing a
countable dense subset preserves area and leaves empty relative interior.
This distinction matters if one instead requires open regions.
-/
namespace OMA.S_mo_208230_c2

open MeasureTheory Metric

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := ↥(sphere (0 : Space) 1)

noncomputable def area : Measure Sphere := Measure.hausdorffMeasure 2

def Fits (P : Finset Sphere) (R : Set Sphere) : Prop :=
  ∃ g : Space ≃ₗᵢ[ℝ] Space, g.toLinearEquiv.det = 1 ∧
    ∀ p ∈ P, g p.val ∈ Subtype.val '' interior R

theorem main : ∀ P : Finset Sphere,
    (P = ∅ → ∀ R : Set Sphere, Fits P R) ∧
    (P.Nonempty → ∃ R : Set Sphere, MeasurableSet R ∧ ¬ Fits P R ∧
      area R = area Set.univ ∧
      ∀ T : Set Sphere, ¬ Fits P T → area T ≤ area R) := by sorry

end OMA.S_mo_208230_c2
