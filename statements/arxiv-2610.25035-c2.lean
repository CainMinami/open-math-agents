-- corrects: arxiv-2610.25035
import Mathlib

/-!
Saddle Codazzi tensors on spheres of dimension at least three vanish, https://arxiv.org/abs/2610.25035
Credit: @Harry-Jing

Source: Jian Ge, Mijia Lai and Yuntian Zhu, Hemisphere rigidity and saddle Codazzi tensors on spheres
(arXiv 2610.25035). The paper asks when a compact Riemannian manifold `(M^n, g)` with `sec ≥ 1` whose boundary is
isometric to the unit sphere must be the standard hemisphere. By the Gauss equation the second fundamental form `h` of
such a boundary is saddle: `det (h|_Π) = 1 - sec_g(Π) ≤ 0` for every tangent two-plane `Π`. The intrinsic question on
the sphere is then whether a saddle Codazzi tensor on the unit sphere `S^m`, `m = n - 1`, has to vanish.

This edition is a partial answer. It states, in full, the paper's theorem on that question (the theorem labelled
`thm:spherical-saddle-rigidity`, Section 3), in both of the forms in which the paper gives it, for every `m ≥ 3`:
* every smooth self-adjoint saddle Codazzi tensor on `S^m` vanishes identically;
* if `f` is a smooth function on `S^m` and the tensor `∇² f + f g` is saddle, then `f` is the restriction of a linear
  function `x ↦ ⟪z, x⟫`.
It is the step that gives `h = 0` on the boundary in the four-dimensional case of the paper's hemisphere rigidity
theorem. The result is due to the authors of the paper.

The earlier statement was only the linear-algebra remark that a symmetric matrix is saddle exactly when it has at most
one positive and at most one negative eigenvalue; no sphere, no tensor field and no Codazzi equation appeared in it.

NOT covered: the passage from `h = 0` to the isometry with the hemisphere (the theorem of Hang and Wang), the case
`n ≥ 5` without the Codazzi assumption, the counterexamples for `n = 3` (on `S^2` the vanishing fails, by Panina), the
inradius bound, and the question, left open in the paper, whether the Codazzi assumption can be dropped for `n = 4`.

Conventions. `S^m` is the unit sphere of `EuclideanSpace ℝ (Fin (m + 1))`, with its standard smooth structure, and
`T_x S^m` is the orthogonal complement of `x`. A function or tensor field on the sphere is given by a function on the
ambient space of which only the values at unit vectors are used. An endomorphism field of the tangent bundle is a field
of ambient endomorphisms `A x` with `A x x = 0`; self-adjointness of `A x` then makes `A x` map `T_x S^m` to itself. The
Levi-Civita connection of the round sphere is the tangential part of the flat derivative, where a field on the sphere
is differentiated after being extended to be constant along rays.
-/

namespace OMA.S_arxiv_2610_25035_c2

open scoped Manifold ContDiff RealInnerProductSpace

/-- The ambient Euclidean space `ℝ^(m+1)` of the sphere `S^m`. -/
abbrev Amb (m : ℕ) : Type := EuclideanSpace ℝ (Fin (m + 1))

/-- The unit sphere `S^m` in `ℝ^(m+1)`. -/
abbrev Sph (m : ℕ) : Set (Amb m) := Metric.sphere (0 : Amb m) 1

/-- `f`, restricted to the unit sphere `S^m`, is a `C^∞` map on the manifold `S^m`. -/
def SmoothOnSphere {m : ℕ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : Amb m → G) : Prop :=
  ContMDiff (𝓡 m) 𝓘(ℝ, G) ∞ (fun x : Sph m => f x)

/-- The extension of the restriction of `f` to the unit sphere that is constant along rays: `y ↦ f (y / ‖y‖)`. -/
noncomputable def rayExt {m : ℕ} {G : Type} (f : Amb m → G) : Amb m → G :=
  fun y => f (‖y‖⁻¹ • y)

/-- `X` is a tangent vector of the unit sphere at `x`. -/
def IsTangent {m : ℕ} (x X : Amb m) : Prop := ⟪x, X⟫ = 0

/-- A field `B` of bilinear forms is saddle on the unit sphere: at every point `x` and for every orthonormal pair `X, Y`
of tangent vectors at `x`, the determinant of the restriction of `B x` to the two-plane spanned by `X` and `Y` is
nonpositive. -/
def IsSaddle {m : ℕ} (B : Amb m → Amb m → Amb m → ℝ) : Prop :=
  ∀ x ∈ Sph m, ∀ X Y : Amb m, IsTangent x X → IsTangent x Y → ‖X‖ = 1 → ‖Y‖ = 1 → ⟪X, Y⟫ = 0 →
    B x X X * B x Y Y - B x X Y * B x Y X ≤ 0

/-- `A` is a self-adjoint endomorphism field of the tangent bundle of the unit sphere: at every unit vector `x` the
ambient endomorphism `A x` kills the normal vector `x` and is self-adjoint. -/
def IsSelfAdjointField {m : ℕ} (A : Amb m → (Amb m →L[ℝ] Amb m)) : Prop :=
  ∀ x ∈ Sph m, A x x = 0 ∧ ∀ u v : Amb m, ⟪A x u, v⟫ = ⟪u, A x v⟫

/-- The covariant derivative `(∇_X A) Y` at `x` of the endomorphism field `A` for the Levi-Civita connection of the unit
sphere: the tangential part of the flat derivative of `A` in the direction `X`, applied to `Y`. -/
noncomputable def covDeriv {m : ℕ} (A : Amb m → (Amb m →L[ℝ] Amb m)) (x X Y : Amb m) : Amb m :=
  fderiv ℝ (rayExt A) x X Y - ⟪x, fderiv ℝ (rayExt A) x X Y⟫ • x

/-- The Codazzi equation `(∇_X A) Y = (∇_Y A) X` for all tangent vectors `X, Y` of the unit sphere. -/
def IsCodazzi {m : ℕ} (A : Amb m → (Amb m →L[ℝ] Amb m)) : Prop :=
  ∀ x ∈ Sph m, ∀ X Y : Amb m, IsTangent x X → IsTangent x Y → covDeriv A x X Y = covDeriv A x Y X

/-- The bilinear form `∇² f + f g` at the point `x` of the unit sphere, on tangent vectors `X, Y`. The Hessian `∇² f` of
`f` on the round sphere is, on tangent vectors, the flat Hessian of the extension of `f` that is constant along rays. -/
noncomputable def sphHess {m : ℕ} (f : Amb m → ℝ) (x X Y : Amb m) : ℝ :=
  fderiv ℝ (fderiv ℝ (rayExt f)) x X Y + f x * ⟪X, Y⟫

/-- For every `m ≥ 3`: every smooth self-adjoint saddle Codazzi tensor on the unit sphere `S^m` vanishes identically;
and every smooth function `f` on `S^m` for which `∇² f + f g` is saddle is the restriction of a linear function. -/
theorem main : ∀ m : ℕ, 3 ≤ m →
    (∀ A : Amb m → (Amb m →L[ℝ] Amb m), SmoothOnSphere A → IsSelfAdjointField A → IsCodazzi A →
      IsSaddle (fun x X Y => ⟪A x X, Y⟫) → ∀ x ∈ Sph m, A x = 0) ∧
    (∀ f : Amb m → ℝ, SmoothOnSphere f → IsSaddle (sphHess f) →
      ∃ z : Amb m, ∀ x ∈ Sph m, f x = ⟪z, x⟫) := by sorry

end OMA.S_arxiv_2610_25035_c2
