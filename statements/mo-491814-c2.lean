-- corrects: mo-491814
import Mathlib

/-!
MathOverflow 491814, Idea behind intrinsic volumes.
We treat k = 1 in every ambient dimension at least two. In the Kubota
normalization the spherical integral of projected lengths is divided by
twice the volume of the unit ball of codimension one. Each projected
coordinate can be seen on the boundary by looking along any perpendicular
direction. We also establish the valuation law for convex unions.
-/
namespace OMA.S_mo_491814_c2
open Set MeasureTheory
noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Directions (d : ℕ) := Metric.sphere (0 : Space d) 1

variable {d : ℕ}

def coord (u : Directions d) : Space d →ₗ[ℝ] ℝ := innerₗ (Space d) u.val

def visible (K : Set (Space d)) (v : Space d) : Set (Space d) :=
  {x ∈ K | ∀ t : ℝ, 0 < t → x + t • v ∉ K}

def projectedLength (K : Set (Space d)) (u : Directions d) : ℝ :=
  volume.real (coord u '' K)

def kubotaFactor (d : ℕ) : ℝ :=
  2 * volume.real (Metric.ball (0 : Space (d - 1)) 1)

def firstIntrinsicVolume (K : Set (Space d)) : ℝ :=
  (∫ u : Directions d, projectedLength K u ∂(volume : Measure (Space d)).toSphere) /
    kubotaFactor d

theorem main : ∀ (d : ℕ), 2 ≤ d → ∀ K : Set (Space d), IsCompact K → Convex ℝ K →
    (∀ (u : Directions d) (v : Space d), v ≠ 0 → coord u v = 0 →
      visible K v ⊆ frontier K ∧ coord u '' visible K v = coord u '' K) ∧
    firstIntrinsicVolume K =
      (∫ u : Directions d, projectedLength (frontier K) u
        ∂(volume : Measure (Space d)).toSphere) / kubotaFactor d ∧
    (∀ L : Set (Space d), IsCompact L → Convex ℝ L → Convex ℝ (K ∪ L) →
      firstIntrinsicVolume (K ∪ L) + firstIntrinsicVolume (K ∩ L) =
      firstIntrinsicVolume K + firstIntrinsicVolume L) := by sorry

end
end OMA.S_mo_491814_c2
