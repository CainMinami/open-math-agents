-- corrects: mo-119510
import Mathlib

/-!
Lefschetz Fixpoint theorem for non-orientable manifolds, https://mathoverflow.net/questions/119510
Credit: @Harry-Jing

What the source asks. The classical Lefschetz theorem says that for a compact ORIENTED manifold `M` and a smooth
map `f : M → M` the intersection number of the diagonal and the graph of `f` equals the Lefschetz number `L(f)`.
The question is whether this version, with the intersection number, also holds for NON-ORIENTABLE compact manifolds.

What the thread answers. Yes: Tom Goodwillie's comment under the question says that one can reduce to the orientable
case, by a bundle over `M` whose total space is orientable, using `f` to make a map of this bundle to itself. (The
posted answer proposes the two-sheeted orientation cover for the same reduction.)

What this edition states. The answer exactly in this form, as a reduction: IF the classical theorem holds for all
compact manifolds with an oriented atlas, THEN the same equality holds for every compact smooth manifold, orientable or
not, and for every smooth self-map. This is the yes of the thread, and it is the whole content of the thread's answer.
The classical oriented theorem is the premise that the question takes as known; it is not in Mathlib, it is an explicit
hypothesis of `main` and it is NOT proved here. In this sense the edition is a partial answer: it settles the passage
from oriented to non-orientable manifolds, which is what is asked, relative to the classical theorem.

What the earlier statement got wrong. It only said that the local intersection number at one fixed point does not
depend on a local orientation, which the question mentions as clear background, and left out the question itself.

Conventions.
* Manifolds are compact Hausdorff smooth manifolds without boundary, modelled on a finite-dimensional real normed
  space `E`; they may be empty or disconnected, and no orientation is assumed in the conclusion.
* Oriented means: all changes of charts of the given atlas have positive Jacobian determinant. Every orientable
  manifold has such an atlas in its smooth structure.
* At a fixed point `x` of `g` the graph of `g` has tangent space `{(v, dg v)}` and the diagonal has tangent space
  `{(w, w)}`, both inside `T_x M × T_x M`. The local intersection number is the sign of the determinant of
  `(v, w) ↦ (v, dg v) + (w, w)`, which equals the sign of `det (1 - dg)`. It needs no orientation, as the
  question says. The graph is put first and the diagonal second: this is the order for which the classical equality
  reads `= L(f)` with no sign; the opposite order multiplies all local numbers by the same sign `(-1)^(dim M)`.
* The intersection number of the graph of an arbitrary smooth `f` with the diagonal is defined as usual: move `f` by a
  homotopy to a smooth `g` whose graph is transverse to the diagonal and add up the local numbers of `g`. The theorem
  says that every number obtained in this way is `L(f)`; if `f` is itself transverse one can take `g = f`. That a
  transverse `g` always exists is the usual transversality theorem and is not part of the statement. For a transverse
  `g` on a compact manifold the fixed points are isolated, hence finite in number, so the sum is a finite sum.
* `L(f)` is the alternating sum of the traces of `f` on singular homology with rational coefficients. Both in the
  hypothesis and in the conclusion it is also asserted that the homology is finite-dimensional and vanishes in large
  degrees, so that `L(f)` is a genuine finite sum of genuine traces.
-/

namespace OMA.S_mo_119510_c2

open CategoryTheory
open scoped Manifold ContDiff

/-- The singular homology `H_k(X; ℚ)`, as a functor of the topological space `X`. -/
noncomputable abbrev rationalHomology (k : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℚ :=
  (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)

/-- The linear map that a continuous self-map of `X` induces on `H_k(X; ℚ)`. -/
noncomputable def homologyMap {X : Type} [TopologicalSpace X] (f : C(X, X)) (k : ℕ) :
    (rationalHomology k).obj (TopCat.of X) →ₗ[ℚ] (rationalHomology k).obj (TopCat.of X) :=
  ((rationalHomology k).map (TopCat.ofHom f)).hom

/-- The Lefschetz number `L(f) = ∑ (-1)^k tr (f_* on H_k(X; ℚ))`. -/
noncomputable def lefschetzNumber {X : Type} [TopologicalSpace X] (f : C(X, X)) : ℚ :=
  ∑ᶠ k : ℕ, (-1 : ℚ) ^ k * LinearMap.trace ℚ _ (homologyMap f k)

section Manifold

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M]

/-- The atlas of `M` is oriented: every change of charts has positive Jacobian determinant wherever it is defined. -/
def HasOrientedAtlas (M : Type) [TopologicalSpace M] [ChartedSpace E M] : Prop :=
  ∀ e ∈ atlas E M, ∀ e' ∈ atlas E M, ∀ x ∈ e.source ∩ e'.source,
    0 < LinearMap.det (fderiv ℝ (e' ∘ e.symm) (e x) : E →ₗ[ℝ] E)

/-- The derivative at `x` of a self-map `g` of `M`. At a fixed point it is an endomorphism of the tangent space
at `x`, which Mathlib identifies with `E` by the preferred chart at `x`. -/
noncomputable def derivativeAt (g : M → M) (x : M) : E →ₗ[ℝ] E :=
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x
  A

/-- For a fixed point `x` of `g`: the determinant of `(v, w) ↦ (v, dg v) + (w, w)`, which compares the tangent
space of the graph of `g` followed by the tangent space of the diagonal with `T_x M × T_x M`. -/
noncomputable def intersectionDet (g : M → M) (x : M) : ℝ :=
  LinearMap.det
    ((LinearMap.id.prod (derivativeAt E g x)).coprod (LinearMap.id.prod LinearMap.id) : E × E →ₗ[ℝ] E × E)

/-- The graph of `g` is transverse to the diagonal: at every fixed point the two tangent spaces span. -/
def GraphTransverseToDiagonal (g : M → M) : Prop :=
  ∀ x, g x = x → intersectionDet E g x ≠ 0

/-- `m` is the intersection number of the graph of `f` with the diagonal: it is the sum of the local intersection
numbers (signs) over the fixed points of a smooth map homotopic to `f` whose graph is transverse to the diagonal. -/
def IsIntersectionNumber (f : C(M, M)) (m : ℤ) : Prop :=
  ∃ g : C(M, M), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g ∧ f.Homotopic g ∧ GraphTransverseToDiagonal E g ∧
    m = ∑ᶠ x ∈ {x : M | g x = x}, (SignType.sign (intersectionDet E g x) : ℤ)

/-- The Lefschetz theorem with the intersection number, for the manifold `M`: the rational homology of `M` is
finite-dimensional and vanishes in large degrees, and for every smooth self-map the intersection number of the graph
with the diagonal is the Lefschetz number. -/
def LefschetzTheoremFor (M : Type) [TopologicalSpace M] [ChartedSpace E M] : Prop :=
  (∀ k, FiniteDimensional ℚ ((rationalHomology k).obj (TopCat.of M))) ∧
  (∃ d, ∀ k, d < k → Subsingleton ((rationalHomology k).obj (TopCat.of M))) ∧
  ∀ f : C(M, M), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f → ∀ m : ℤ, IsIntersectionNumber E f m →
    (m : ℚ) = lefschetzNumber f

end Manifold

/-- If the classical Lefschetz theorem holds for all compact oriented manifolds, then it holds, with the intersection
number, for all compact manifolds, orientable or not. -/
theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [ChartedSpace E X]
      [IsManifold 𝓘(ℝ, E) ∞ X], HasOrientedAtlas E X → LefschetzTheoremFor E X) →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Type) [TopologicalSpace M] [CompactSpace M] [T2Space M] [ChartedSpace E M]
      [IsManifold 𝓘(ℝ, E) ∞ M], LefschetzTheoremFor E M := by sorry

end OMA.S_mo_119510_c2
