-- corrects: mo-155566
import Mathlib

/-!
MathOverflow 155566, primary question. Choose the cylinder axis as the z-axis
and the mirror as z = 0. Observe the upper side (either side by orientation).
Only one-time transition laws are needed for expected occupation. At age t
the three independent standard normals are scaled by √(2Dt). For reflected
Brownian motion in a half-space the normal path is the absolute value of
the free normal path. Births have intensity J per unit volume and time,
with independent exponential survival. All integrals are nonnegative.
-/
namespace OMA.S_mo_155566_c2
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

abbrev Plane := ℝ × ℝ
def normal := gaussianReal 0 1
def planar := normal.prod normal
def scale (D t : ℝ) := Real.sqrt (2 * D * t)
def disk (R : ℝ) : Plane → ℝ≥0∞ :=
  {x : Plane | x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2}.indicator (fun _ => 1)
def rate (J L t : ℝ) := ENNReal.ofReal (J * Real.exp (-L * t))

/-- Response to every nonnegative measurable spatial detector. In free
space births occur on both sides, but only the upper side is observed. -/
def count (mirror : Bool) (J L D R : ℝ) (f : Plane × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), rate J L t *
    ∫⁻ w : Plane, ∫⁻ x : Plane, disk R x *
      ∫⁻ z in (if mirror then Ici (0 : ℝ) else univ),
        ∫⁻ b : ℝ, (Ici (0 : ℝ)).indicator
          (fun q => f (x + scale D t • w, q))
          (if mirror then |z + scale D t * b| else z + scale D t * b)
          ∂normal ∂volume ∂volume ∂planar

/-- Transverse profile evaluated at any point, in particular (d,0)
in coordinates with first axis pointing towards the observation point. -/
def profile (J L D R : ℝ) (y : Plane) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), rate J L t *
    ∫⁻ w : Plane, disk R (y - scale D t • w) ∂planar

theorem main : ∀ J L D R : ℝ, 0 < J → 0 < L → 0 < D → 0 < R →
    (∀ (f : Plane × ℝ → ℝ≥0∞), Measurable f → ∀ mirror : Bool,
      count mirror J L D R f =
        ∫⁻ y : Plane, profile J L D R y * ∫⁻ z in Ici (0 : ℝ), f (y,z)) ∧
    Measurable (profile J L D R) ∧
    (∀ y : Plane, 0 < profile J L D R y ∧ profile J L D R y ≤ ENNReal.ofReal (J / L)) ∧
    (∀ d : ℝ, 0 ≤ d → HasDerivAt
      (fun _ : ℝ => (profile J L D R (d,0)).toReal) 0 0) := by sorry

end
end OMA.S_mo_155566_c2
