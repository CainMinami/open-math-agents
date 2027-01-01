-- corrects: mo-221884
import Mathlib

/-!
For a C² height graph, give the differential relation for the prescribed
Gauss curvature on any patch. Also test whether a modification preserving
the rotational symmetry of Re((x+i y)^n) can include the centre.
The rotation is specified by its columns (c,s), (-s,c). The condition
s ≠ 0 covers all fundamental rotations of order n ≥ 3.
-/
namespace OMA.S_mo_221884_c2

abbrev Plane := ℝ × ℝ
def u : Plane := (1,0)
def v : Plane := (0,1)
noncomputable def H (f : Plane → ℝ) (p : Plane) :=
  fderiv ℝ (fderiv ℝ f) p

noncomputable def W (f : Plane → ℝ) (p : Plane) :=
  1 + (fderiv ℝ f p u)^2 + (fderiv ℝ f p v)^2

/- The induced metric and the second fundamental form for the upward normal. -/
noncomputable def firstForm (f : Plane → ℝ) (p x y : Plane) :=
  x.1*y.1 + x.2*y.2 + fderiv ℝ f p x * fderiv ℝ f p y
noncomputable def secondForm (f : Plane → ℝ) (p x y : Plane) :=
  H f p x y / Real.sqrt (W f p)
noncomputable def detForm (B : Plane → Plane → ℝ) :=
  B u u * B v v - B u v * B v u
noncomputable def gauss (f : Plane → ℝ) (p : Plane) :=
  detForm (secondForm f p) / detForm (firstForm f p)

theorem main : ∀ (a : ℝ), a ≠ 0 → ∀ (f : Plane → ℝ) (U : Set Plane),
    IsOpen U → ContDiffOn ℝ 2 f U →
    ((∀ p ∈ U, gauss f p = -1 / a^2) ↔
      ∀ p ∈ U, a^2 * (H f p u u * H f p v v - (H f p u v)^2) +
        (1 + (fderiv ℝ f p u)^2 + (fderiv ℝ f p v)^2)^2 = 0) ∧
    (0 ∈ U → ∀ (R : Plane →L[ℝ] Plane) (c s : ℝ),
      c^2 + s^2 = 1 → s ≠ 0 → R u = c • u + s • v →
      R v = (-s) • u + c • v → (∀ p ∈ U, f (R p) = f p) →
      gauss f 0 ≠ -1 / a^2) := by sorry

end OMA.S_mo_221884_c2
