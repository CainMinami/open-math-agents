-- corrects: mo-306703
import Mathlib

/-!
MathOverflow 306703, Shapes defined by points.
We prove the only-if direction for all connected proper subsets of the Euclidean
plane, in particular for one-dimensional connected curves. The whole plane
would itself have just one image. Copies are counted as sets, allowing both
orientations. Noncollinearity is expressed by the signed area determinant.
-/
namespace OMA.S_mo_306703_c2

def Copy (S T : Set ℂ) : Prop :=
  ∃ f : ℂ ≃ ℂ, (∃ r : ℝ, 0 < r ∧ ∀ x y, dist (f x) (f y) = r * dist x y) ∧
    f '' S = T

def Triangle (x y z : ℂ) : Prop :=
  (y - x).re * (z - x).im ≠ (y - x).im * (z - x).re

theorem main : ∀ S : Set ℂ, IsConnected S → S ≠ Set.univ →
    (∀ x y z : ℂ, Triangle x y z →
      ∃! T : Set ℂ, Copy S T ∧ x ∈ T ∧ y ∈ T ∧ z ∈ T) →
    ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ S = Metric.sphere c r := by sorry

end OMA.S_mo_306703_c2
