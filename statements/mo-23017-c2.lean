-- corrects: mo-23017
import Mathlib

/-!
Relationship between geodesics and curvature lines on surfaces?, https://mathoverflow.net/questions/23017
Credit: @pankajarm
Partial answer: which geodesics are curvature lines (the quoted "the curvature lines are geodesic lines" is false in
general; when a curvature line is a geodesic is not characterised here). The surface is {F = 0} in ℝ³ with F of class C² and ∇F ≠ 0 along the curve r, which is C² and regular.
`main` proves: (1) a geodesic that is also a curvature line lies in a plane (Cartan's "zero torsion"); (2) conversely,
a geodesic with r'' nowhere zero that lies in a plane is a curvature line. So a non-planar geodesic, even one started
tangent to a curvature line, is never a curvature line. This is a classical fact.
Geodesics have constant-speed parameter (r'' parallel to ∇F); curvature lines are defined by Rodrigues' condition.
The second question, on connections with holonomy given by umbilic indices, is not covered.
-/

namespace OMA.S_mo_23017_c2

/-- The gradient of `F`, a normal vector of the surface `F = 0`. -/
noncomputable def grad (F : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => fderiv ℝ F p (Pi.single i 1)

/-- `r` is a regular `C²` curve on the surface `F = 0`, which is smooth along `r`. -/
def CurveOn (F : (Fin 3 → ℝ) → ℝ) (r : ℝ → Fin 3 → ℝ) : Prop :=
  ContDiff ℝ 2 F ∧ ContDiff ℝ 2 r ∧ ∀ t, F (r t) = 0 ∧ grad F (r t) ≠ 0 ∧ deriv r t ≠ 0

/-- Geodesic: the acceleration is normal to the surface. -/
def IsGeodesic (F : (Fin 3 → ℝ) → ℝ) (r : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t, ∃ k : ℝ, deriv (deriv r) t = k • grad F (r t)

/-- Line of curvature (Rodrigues): along `r` the normal turns in the direction of `r'`,
modulo the normal direction. -/
def IsCurvatureLine (F : (Fin 3 → ℝ) → ℝ) (r : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t, ∃ l m : ℝ, deriv (fun s => grad F (r s)) t = l • deriv r t + m • grad F (r t)

/-- `r` lies in an affine plane with normal vector `w`. -/
def IsPlanar (r : ℝ → Fin 3 → ℝ) : Prop :=
  ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ ∀ t, w ⬝ᵥ r t = w ⬝ᵥ r 0

theorem main :
    ∀ (F : (Fin 3 → ℝ) → ℝ) (r : ℝ → Fin 3 → ℝ), CurveOn F r → IsGeodesic F r →
      (IsCurvatureLine F r → IsPlanar r) ∧
      ((∀ t, deriv (deriv r) t ≠ 0) → (IsCurvatureLine F r ↔ IsPlanar r)) := by sorry

end OMA.S_mo_23017_c2
