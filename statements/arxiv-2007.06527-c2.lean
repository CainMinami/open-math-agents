-- corrects: arxiv-2007.06527
import Mathlib

/-!
# Biharmonic submanifolds of spheres have constant mean curvature

Source: https://arxiv.org/abs/2007.06527 (version 1), Introduction: "Any biharmonic submanifold in
an Euclidean sphere is CMC" (a conjecture quoted there). CMC means constant mean curvature.

**What was wrong.** The statement was a remark on an inequality between real numbers for the
generalized Clifford tori. Biharmonic maps did not appear.

**What changed.** The conjecture is stated, in every dimension and every codimension.

Notes.
* The claim is local, because the norm of the mean curvature vector is constant on a connected
  manifold if it is locally constant. So the submanifold is given by an immersion u of a connected
  open set U of ℝᵐ into the unit sphere of ℝⁿ⁺¹, with the induced metric g. The immersion need not
  be injective.
* Δ is the Laplace-Beltrami operator of g, with the sign of the analysts, applied to each coordinate
  of u. The mean curvature vector H of u in the sphere satisfies m H = Δu + m u.
* An isometric immersion u into the sphere is biharmonic if and only if ΔΔu + 2m Δu is at each point
  a multiple of u. This is the Euler-Lagrange equation of the bienergy, the integral of |Δu|² -
  |du|⁴ over maps u into the sphere with a fixed metric g on U, for a map with |du|² = m.
* Examples. For the sphere with radius r in a great sphere one dimension higher, the equation gives
  r² = 1/2 or r = 1, as it must. For the product of two spheres with radius 1/√2 it holds in all
  dimensions. All these examples have constant mean curvature.
* Minimal submanifolds are biharmonic with H = 0. For curves (m = 1) and for hypersurfaces of
  spheres with small dimension the claim is known. The general case is open.
-/

namespace OMA.S_arxiv_2007_06527_c2

open scoped ContDiff

/-- The partial derivative in the direction i. -/
noncomputable def pd {m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin m)
    (f : EuclideanSpace ℝ (Fin m) → F) (x : EuclideanSpace ℝ (Fin m)) : F :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The metric induced by u. -/
noncomputable def metric {m n : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => inner ℝ (pd i u x) (pd j u x)

/-- The Laplace-Beltrami operator of the metric g on functions with values in a vector space. -/
noncomputable def laplacian {m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → F) (x : EuclideanSpace ℝ (Fin m)) : F :=
  (Real.sqrt (g x).det)⁻¹ •
    ∑ i, pd i (fun y => ∑ j, (Real.sqrt (g y).det * (g y)⁻¹ i j) • pd j f y) x

/-- A biharmonic immersion of a connected open set into a unit sphere has a mean curvature
vector with constant norm. -/
theorem main : ∀ (m n : ℕ) (U : Set (EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (n + 1))),
    IsOpen U → IsPreconnected U → ContDiffOn ℝ ∞ u U →
    (∀ x ∈ U, ‖u x‖ = 1 ∧ Function.Injective (fderiv ℝ u x)) →
    (∀ x ∈ U, ∃ c : ℝ, laplacian (metric u) (laplacian (metric u) u) x +
      (2 * (m : ℝ)) • laplacian (metric u) u x = c • u x) →
    ∃ H : ℝ, ∀ x ∈ U, ‖laplacian (metric u) u x + (m : ℝ) • u x‖ = H := by
  sorry

end OMA.S_arxiv_2007_06527_c2
