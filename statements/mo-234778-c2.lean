-- corrects: mo-234778
import Mathlib

/-!
Can any smooth triangulation of a smooth manifold be blurred?, https://mathoverflow.net/questions/234778
Credit: @pankajarm
Partial answer. `main` constructs blurrings (smooth homotopies, C^infinity, as in the question) in two cases.
(1) The manifold is an open subset W of a finite-dimensional real normed space and the triangulation is rectilinear: more
generally, for any locally finite cover of W by relatively closed convex cells. (2) The manifold is a round sphere and the
simplices are spherical: more generally, for any locally finite cover by closed cells cut out by convex cones without 0;
this contains the hyperplane triangulation of the sphere used as example in the question.
Triangulations with curved simplices, and general manifolds, are not covered, so the question itself stays open here.
The parent asked for real-analytic homotopies, where blurring fails for trivial reasons; here smooth means C^infinity.
-/

namespace OMA.S_mo_234778_c2

open scoped Manifold ContDiff
open TopologicalSpace

/-- `h` is a blurring of the family of cells `K` on the manifold `M`: it is smooth, starts at the identity, keeps
every cell inside itself at all times in `[0,1]`, and at time `1` maps a neighbourhood of each cell into that cell. -/
def IsBlurring {E H M ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (K : ι → Set M) (h : ℝ × M → M) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ h ∧
  (∀ x, h (0, x) = x) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, Set.MapsTo (fun x => h (t, x)) (K i) (K i)) ∧
  ∀ i, ∃ U : Set M, IsOpen U ∧ K i ⊆ U ∧ Set.MapsTo (fun x => h (1, x)) U (K i)

theorem main :
    (∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (W : Opens E) (K : ι → Set W),
      LocallyFinite K → (∀ i, IsClosed (K i)) → (⋃ i, K i) = Set.univ →
      (∀ i, Convex ℝ (Subtype.val '' K i)) →
      ∃ h : ℝ × W → W, IsBlurring 𝓘(ℝ, E) K h) ∧
    (∀ (E ι : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ)
      [Fact (Module.finrank ℝ E = n + 1)] (C : ι → Set E),
      (∀ i, Convex ℝ (C i)) → (∀ i, (0 : E) ∉ C i) →
      (∀ i, ∀ c : ℝ, 0 < c → ∀ x ∈ C i, c • x ∈ C i) →
      LocallyFinite (fun i => {x : Metric.sphere (0 : E) 1 | (x : E) ∈ C i}) →
      (∀ i, IsClosed {x : Metric.sphere (0 : E) 1 | (x : E) ∈ C i}) →
      (⋃ i, {x : Metric.sphere (0 : E) 1 | (x : E) ∈ C i}) = Set.univ →
      ∃ h : ℝ × Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1,
        IsBlurring (𝓡 n) (fun i => {x : Metric.sphere (0 : E) 1 | (x : E) ∈ C i}) h) := by sorry

end OMA.S_mo_234778_c2
