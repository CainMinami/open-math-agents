-- corrects: mo-421433
import Mathlib

/-!
Scalar curvature of homogeneous bounded domains, https://mathoverflow.net/questions/421433
Credit: @pankajarm

This is a partial answer: it proves "yes" for the unit disc D in ℂ, for every conformal metric h(z)|dz|² (in one
variable this is the same as Hermitian or Kähler) that is homogeneous, i.e. whose holomorphic isometries act
transitively on D. Domains in ℂⁿ with n > 1 are not covered, and the classical fact that a homogeneous bounded
domain in ℂ is biholomorphic to D is not proved here.
`main`: no regularity of h is assumed. Homogeneity forces h(z) = h(0) / (1 − |z|²)², a multiple of the Bergman
metric, and the scalar curvature −Δ(log h)/h (twice the Gaussian curvature) is the constant −8/h(0) < 0.
Here "homogeneous" asks that for each w in D some biholomorphism g of D with g(0) = w satisfies
h(g(z)) |g'(z)|² = h(z); the whole automorphism group is not assumed to act by isometries.
-/

namespace OMA.S_mo_421433_c2

open Metric Set

/-- The unit disc. -/
def D : Set ℂ := ball 0 1

/-- `g` is a biholomorphism of the disc and an isometry of `h(z)|dz|²`. -/
def IsHolIsometry (h : ℂ → ℝ) (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g D ∧ MapsTo g D D ∧
    (∃ g' : ℂ → ℂ, DifferentiableOn ℂ g' D ∧ MapsTo g' D D ∧ LeftInvOn g' g D ∧ RightInvOn g' g D) ∧
    ∀ z ∈ D, h (g z) * ‖deriv g z‖ ^ 2 = h z

/-- The Laplacian `f_xx + f_yy` of a function on `ℂ = ℝ²`. -/
noncomputable def laplace (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  deriv (deriv fun t : ℝ => f (z + t)) 0 + deriv (deriv fun t : ℝ => f (z + t * Complex.I)) 0

/-- Scalar curvature of the metric `h (dx² + dy²)`. -/
noncomputable def scalarCurvature (h : ℂ → ℝ) (z : ℂ) : ℝ :=
  -laplace (fun w => Real.log (h w)) z / h z

theorem main : ∀ h : ℂ → ℝ, (∀ z ∈ D, 0 < h z) →
    (∀ w ∈ D, ∃ g, IsHolIsometry h g ∧ g 0 = w) →
    (∀ z ∈ D, h z = h 0 / (1 - ‖z‖ ^ 2) ^ 2) ∧
    ∀ z ∈ D, scalarCurvature h z = -8 / h 0 ∧ scalarCurvature h z < 0 := by sorry

end OMA.S_mo_421433_c2
