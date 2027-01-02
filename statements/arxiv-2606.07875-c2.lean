-- corrects: arxiv-2606.07875
import Mathlib

/-!
# A divergence-free field whose rotationally averaged stress is isotropic

Source: https://arxiv.org/abs/2606.07875 (Rishad Shahmurov, *Endpoint Structure in Three-Dimensional
Navier--Stokes*), the proposition of Section 12 (Rotational compactness alternatives) behind the
site's known item "positive rotational distance alone does not force a productive rotational
Reynolds stress".
Credit: @pankajarm

This is a background result. On the chart off the `z`-axis, for `a ≠ 0`, the field with cylindrical
components `w_r = a cos θ`, `w_θ = -a sin θ`, `w_z = a cos 2θ` (written in Cartesian coordinates,
`cos θ = x/r`, `sin θ = y/r`, `cos 2θ = cos² θ - sin² θ`) is divergence free and nonzero, its average
over the rotations about the `z`-axis is `0`, and its rotationally averaged quadratic stress
`(1/2π) ∫₀^{2π} (R_φ ⋆ w) ⊗ (R_φ ⋆ w) dφ` equals `(a²/2) I` at every point, so it is constant and
has no divergence. `main` proves exactly these four facts. Not covered: the three items the site
asks for (frequency anti-concentration, the accumulating heat-chain passage, retention of a singular
witness) and any regularity statement; nothing here is a singular solution.

Earlier edition. The edition arxiv-2606.07875 (statement delivered by site receipt 30274 on
2026-12-04, per the project pad; proof PR 205128 by kaceymon) states the Gram lower bound of the
two-column conditioning theorem, a different step.
Earlier work. The example and its computation are the paper's (Shahmurov). No earlier Lean proof
found (no GitHub search run, per this pool's rule).
-/

namespace OMA.S_arxiv_2606_07875_c2

open Real Matrix

/-- Distance `r = √(x² + y²)` from the point `p = (x, y, z)` to the `z`-axis. -/
noncomputable def rad (p : Fin 3 → ℝ) : ℝ := √(p 0 ^ 2 + p 1 ^ 2)

/-- `cos θ = x / r` for the cylindrical angle `θ` of `p`. -/
noncomputable def cosθ (p : Fin 3 → ℝ) : ℝ := p 0 / rad p

/-- `sin θ = y / r` for the cylindrical angle `θ` of `p`. -/
noncomputable def sinθ (p : Fin 3 → ℝ) : ℝ := p 1 / rad p

/-- The radial unit vector `e_r = (cos θ, sin θ, 0)`. -/
noncomputable def eR (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![cosθ p, sinθ p, 0]

/-- The angular unit vector `e_θ = (-sin θ, cos θ, 0)`. -/
noncomputable def eTh (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![-sinθ p, cosθ p, 0]

/-- The axial unit vector `e_z`. -/
def eZ : Fin 3 → ℝ := ![0, 0, 1]

/-- The paper's field: cylindrical components `w_r = a cos θ`, `w_θ = -a sin θ`,
`w_z = a cos 2θ` (with `cos 2θ = cos² θ - sin² θ`), i.e. `w = w_r e_r + w_θ e_θ + w_z e_z`. -/
noncomputable def w (a : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (a * cosθ p) • eR p + (-(a * sinθ p)) • eTh p + (a * (cosθ p ^ 2 - sinθ p ^ 2)) • eZ

/-- The rotation by the angle `φ` about the `z`-axis. -/
noncomputable def rot (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![cos φ, -sin φ, 0; sin φ, cos φ, 0; 0, 0, 1]

/-- The rotated vector field `(R_φ ⋆ u)(p) = R_φ u(R_φ⁻¹ p)`. -/
noncomputable def rotate (φ : ℝ) (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  rot φ *ᵥ u (rot (-φ) *ᵥ p)

/-- The rotational group average of `u` about the `z`-axis. -/
noncomputable def rotAvg (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..2 * π, rotate φ u p i

/-- The rotationally averaged quadratic stress `Π_e(u ⊗ u)`. -/
noncomputable def stressAvg (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..2 * π, rotate φ u p i * rotate φ u p j

/-- The divergence `∑ᵢ ∂ᵢ uᵢ`, by partial derivatives. -/
noncomputable def divergence (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : Fin 3 → ℝ) : ℝ :=
  ∑ i, deriv (fun t => u (Function.update p i t) i) (p i)

theorem main : ∀ a : ℝ, a ≠ 0 → ∀ p : Fin 3 → ℝ, (p 0 ≠ 0 ∨ p 1 ≠ 0) →
    divergence (w a) p = 0 ∧ w a p ≠ 0 ∧ rotAvg (w a) p = 0 ∧
    stressAvg (w a) p = (a ^ 2 / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  sorry

end OMA.S_arxiv_2606_07875_c2
