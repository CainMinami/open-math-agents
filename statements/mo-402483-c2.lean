-- corrects: mo-402483
import Mathlib

/-!
How to understand the constant rank theorem for semilinear elliptic equations,
https://mathoverflow.net/questions/402483
Credit: @pankajarm
This is a partial answer. (1) The constant rank theorem is proved in the basic case of two variables and a constant right
side: if u is C^2 on a connected open set U of the plane, Laplacian of u = c on U, and D^2 u is positive semidefinite on U,
then D^2 u has the same kernel, hence the same rank, at all points of U. The reason is geometric: for a fixed direction e
the function D^2 u(e, e) is harmonic and nonnegative, so if it vanishes at one point it vanishes on U; a flat direction
of the graph at one point is a flat direction everywhere.
(2) For f > 0 of one variable, the structure condition f f'' ≤ 2 f'^2 on the line says exactly that 1/f is convex.
The theorem is due to Caffarelli-Friedman and Korevaar-Lewis; nonconstant f(u, ∇u) and dimension above 2 are not
covered by (1).
-/

namespace OMA.S_mo_402483_c2

/-- The Hessian `D^2 u (z)` as a linear map `v ↦ D^2 u (z) (v, ·)`. -/
noncomputable def hess (u : ℂ → ℝ) (z : ℂ) : ℂ →ₗ[ℝ] (ℂ →L[ℝ] ℝ) :=
  (fderiv ℝ (fderiv ℝ u) z : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)

theorem main :
    (∀ (U : Set ℂ) (u : ℂ → ℝ) (c : ℝ), IsOpen U → IsPreconnected U → ContDiffOn ℝ 2 u U →
      (∀ z ∈ U, Laplacian.laplacian u z = c) → (∀ z ∈ U, ∀ e : ℂ, 0 ≤ hess u z e e) →
      ∀ z ∈ U, ∀ w ∈ U, LinearMap.ker (hess u z) = LinearMap.ker (hess u w) ∧
        (hess u z).rank = (hess u w).rank) ∧
    (∀ f : ℝ → ℝ, ContDiff ℝ 2 f → (∀ t, 0 < f t) →
      ((∀ t, f t * deriv (deriv f) t ≤ 2 * (deriv f t) ^ 2) ↔
        ConvexOn ℝ Set.univ (fun t => (f t)⁻¹))) := by sorry

end OMA.S_mo_402483_c2
