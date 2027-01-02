-- corrects: mo-420736
import Mathlib

/-!
# Manifolds with nonpositive radial curvature: warped-product obstruction and 3D counterexample

Source: https://mathoverflow.net/questions/420736
Credit: @yhay81

The parent statement (`mo-420736`, importing only `Mathlib.Init`) replaced all calculus derivatives
by hardcoded `Rat` formulas and assumed `1 ≤ f'` as an unproved hypothesis on `Rat` numbers
rather than deriving it from `f'(0) = 1` and `K_rad = -f''/f ≤ 0`.

This corrected edition states both parts over `ℝ` using genuine Mathlib `deriv`:
1. (Warped-product obstruction) For any `C^2` function `f : ℝ → ℝ` with `f 0 = 0`, `deriv f 0 = 1`,
   `∀ r > 0, 0 < f r`, and nonpositive radial sectional curvature
   `∀ r > 0, -(deriv (deriv f) r) / f r ≤ 0`, the derivative satisfies `1 ≤ deriv f r` for all
   `r ≥ 0`, and hence the tangential sectional curvature `(1 - (deriv f r)^2) / (f r)^2 ≤ 0` for
   all `r > 0`.
2. (Explicit 3D counterexample on `ℝ³`) For `B r θ = r * sin θ + r^3 * ((2 + r^2) / (1 + r^2)) * (sin θ)^3`
   in the geodesic polar metric `dr² + r² dθ² + B(r, θ)² dφ²`:
   - `B r θ ^ 2 - (r * sin θ) ^ 2 ≥ 0` for all `r, θ : ℝ` (so `g ≥ g_Eucl` globally);
   - for all `r > 0`, `θ` with `0 < sin θ`, and `(u, v) ≠ (0, 0)`, the radial sectional curvature
     `radialK r θ u v` computed from the genuine second partial derivative `∂²B/∂r²` is `≤ 0`;
   - yet along the equator `θ = π / 2`, the tangential sectional curvature `tangentialK r (π / 2)`
     computed from the genuine partial derivatives `∂B/∂r` and `∂²B/∂θ²` equals
     `2 * r ^ 2 / ((r ^ 2 + 1) * (r ^ 4 + 3 * r ^ 2 + 1)) > 0` for all `r > 0`.

Not covered: derivation of the Riemannian sectional curvature formulas in geodesic polar
coordinates from the Levi-Civita connection on a general 3-manifold.
-/

namespace OMA.S_mo_420736_c2

/-- Azimuthal metric coefficient `B(r, θ) = r sin θ + r^3 ((2 + r^2) / (1 + r^2)) sin^3 θ`. -/
noncomputable def metricB (r θ : ℝ) : ℝ :=
  r * Real.sin θ + r ^ 3 * ((2 + r ^ 2) / (1 + r ^ 2)) * Real.sin θ ^ 3

/-- Radial sectional curvature `K(∂_r, u ∂_θ + v ∂_φ)` computed with genuine `deriv`. -/
noncomputable def radialK (r θ u v : ℝ) : ℝ :=
  -(v ^ 2 * metricB r θ * deriv (fun s => deriv (fun t => metricB t θ) s) r) /
    (u ^ 2 * r ^ 2 + v ^ 2 * metricB r θ ^ 2)

/-- Tangential sectional curvature `K(∂_θ, ∂_φ)` computed with genuine `deriv`. -/
noncomputable def tangentialK (r θ : ℝ) : ℝ :=
  (-(r * deriv (fun α => deriv (fun β => metricB r β) α) θ) -
    r ^ 2 * deriv (fun t => metricB t θ) r) / (r ^ 3 * metricB r θ)

theorem main :
    (∀ f : ℝ → ℝ, ContDiff ℝ 2 f → f 0 = 0 → deriv f 0 = 1 →
      (∀ r : ℝ, 0 < r → 0 < f r) →
      (∀ r : ℝ, 0 < r → -(deriv (deriv f) r) / f r ≤ 0) →
      (∀ r : ℝ, 0 ≤ r → 1 ≤ deriv f r) ∧
      (∀ r : ℝ, 0 < r → (1 - deriv f r ^ 2) / f r ^ 2 ≤ 0)) ∧
    (∀ r θ : ℝ, 0 ≤ metricB r θ ^ 2 - (r * Real.sin θ) ^ 2) ∧
    (∀ r θ u v : ℝ, 0 < r → 0 < Real.sin θ → (u ≠ 0 ∨ v ≠ 0) →
      0 < metricB r θ ∧ radialK r θ u v ≤ 0) ∧
    (∀ r : ℝ, 0 < r →
      tangentialK r (Real.pi / 2) =
        2 * r ^ 2 / ((r ^ 2 + 1) * (r ^ 4 + 3 * r ^ 2 + 1)) ∧
      0 < tangentialK r (Real.pi / 2)) := by
  sorry

end OMA.S_mo_420736_c2
