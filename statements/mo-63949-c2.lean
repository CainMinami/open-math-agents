-- corrects: mo-63949
import Mathlib

/-!
# Hessian of sums of Euclidean distance functions and nondegeneracy

Source: https://mathoverflow.net/questions/63949
Credit: @Genbox, @yhay81

The parent statement (`mo-63949`) only computed the first and second ordinary derivatives of
`z ↦ |z - p|` on the 1-dimensional real line `ℝ`. The MathOverflow question asks whether the
symmetric bilinear form `b(x, x_1, ..., x_n) = ∑_{i=1}^n Hess(d_{x_i})(x)` is almost everywhere
nondegenerate on a complete Riemannian manifold `M`.

This corrected edition states the exact Euclidean-space characterization in any real inner product
space `E` (in particular `ℝ^k` for every `k ≥ 1`) for any finite family of points `pts : Fin n → E`
distinct from `x`:
1. For every `p ≠ x`, the second Fréchet derivative `hessDist p x` of `z ↦ ‖z - p‖` at `x` equals
   `‖x - p‖⁻¹ * (inner ℝ u v - ‖x - p‖⁻¹ ^ 2 * inner ℝ (x - p) u * inner ℝ (x - p) v)`.
   In particular, for a single point (`n = 1`), `hessDist p x (x - p) v = 0` for all `v`, so it is
   always degenerate in every dimension.
2. For any finite family `pts : Fin n → E` with `∀ i, pts i ≠ x`, the sum of Hessians
   `b(u, v) = ∑ i, hessDist (pts i) x u v` is positive semidefinite, and is strictly positive
   definite (hence nondegenerate) whenever there exist `i, j : Fin n` such that `x - pts i` and
   `x - pts j` are linearly independent over `ℝ`. Conversely, if all `x - pts i` are scalar
   multiples of a single nonzero vector `w`, then `b w u = 0` for all `u` (so `b` is degenerate).

Not covered: curved Riemannian manifolds beyond Euclidean spaces, and measure-theoretic almost
everywhere nondegeneracy on geodesic ball products in general manifolds.
-/

namespace OMA.S_mo_63949_c2

/-- The Hessian (second Fréchet derivative) of the distance function `z ↦ ‖z - p‖` at `x`. -/
noncomputable def hessDist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p x u v : E) : ℝ :=
  fderiv ℝ (fun z => fderiv ℝ (fun w => ‖w - p‖) z) x u v

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
      (∀ (p x : E), x ≠ p →
        (∀ u v : E, hessDist p x u v =
          ‖x - p‖⁻¹ * (inner ℝ u v - ‖x - p‖⁻¹ ^ 2 * inner ℝ (x - p) u * inner ℝ (x - p) v)) ∧
        (∀ v : E, hessDist p x (x - p) v = 0)) ∧
      (∀ (n : ℕ) (x : E) (pts : Fin n → E), (∀ i, pts i ≠ x) →
        let b : E → E → ℝ := fun u v => ∑ i : Fin n, hessDist (pts i) x u v
        (∀ v : E, 0 ≤ b v v) ∧
        ((∃ i j : Fin n, LinearIndependent ℝ ![x - pts i, x - pts j]) →
          (∀ v : E, v ≠ 0 → 0 < b v v) ∧ (∀ v : E, (∀ u : E, b v u = 0) → v = 0)) ∧
        ((∃ w : E, w ≠ 0 ∧ ∀ i : Fin n, ∃ c : ℝ, x - pts i = c • w) →
          ∃ w : E, w ≠ 0 ∧ ∀ u : E, b w u = 0)) := by
  sorry

end OMA.S_mo_63949_c2
