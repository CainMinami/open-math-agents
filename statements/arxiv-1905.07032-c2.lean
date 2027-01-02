-- corrects: arxiv-1905.07032
import Mathlib

/-!
Fourier frames for surface-carried measures, https://arxiv.org/abs/1905.07032
Credit: @Harry-Jing

WHAT THE SOURCE ASKS. A. Iosevich, C.-K. Lai, B. Liu and E. Wyman, Section 1.3, Question 3: let `M` be a compact
Riemannian manifold without boundary; for which subsets `D ⊂ M` does `L²(D)` possess an orthogonal basis of
eigenfunctions of the Laplace-Beltrami operator?

WHAT IS STATED HERE: a PARTIAL answer, the one the paper itself gives (its Theorem 1.7, the analogue of Fuglede's
theorem on lattice tiles): if `D ⊂ M` has positive measure and tiles `M` by a subgroup `G` of the isometries of `M`,
then `L²(D)` has an orthogonal basis of eigenfunctions. It is stated for every compact Riemannian manifold, every
subgroup `G` (not assumed finite or abelian) and for real and for complex scalars. The result is due to the four
authors.

WHAT IS ASSUMED FROM THE CLASSICAL THEORY. The paper starts from the spectral theorem for the Laplacian of a compact
manifold: `L²(M)` itself has an orthonormal basis of eigenfunctions. Mathlib does not have this theorem, so it is the
explicit hypothesis `spectral` of `main`. It holds for every compact Riemannian manifold, and it is literally the case
`D = M`, `G = 1` of the conclusion; the theorem says that this case implies the result for every tile.

WHAT IS NOT COVERED. The full characterization of the admissible `D` asked for in Question 3 stays open: nothing is said
about sets `D` that do not tile `M` by a subgroup of isometries. The spectral theorem is not proved here.

WHAT WAS WRONG BEFORE. The earlier statement only said that some arc of the flat circle has no such basis, one negative
instance that does not address the question; here the sufficient condition of the paper is stated for all `M` and `D`.

CONVENTIONS. `M` is modelled on a finite-dimensional real normed space `E` without boundary, carries a smooth
Riemannian metric, and its extended distance is the Riemannian one (infinite between different components, so `M` need
not be connected). The volume is the Hausdorff measure of dimension `dim M` of that distance, which is the Riemannian
volume up to a constant factor depending only on `dim M`; such a factor changes neither the eigenfunctions nor
orthogonality. The equation `Δ f = -a f` is written through Green's formula against all smooth real test functions,
which for smooth `f` is equivalent to the pointwise equation. The paper writes the eigenvalue `a` as the square of the
frequency. An orthogonal basis is normalized, that is, given as a `HilbertBasis`.
-/

namespace OMA.S_arxiv_1905_07032_c2

open MeasureTheory Manifold Bundle Set
open scoped ContDiff

/-- The Riemannian volume of `M` (up to a constant factor): the Hausdorff measure of dimension `dim M = dim E` of the
Riemannian distance. -/
noncomputable def vol (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [EMetricSpace M] [MeasurableSpace M] [BorelSpace M] : Measure M :=
  Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ)

section

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [EMetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

/-- The Riemannian gradient of a real function: the tangent vector at `x` that represents the differential of `ψ` at `x`
for the inner product of the tangent space. -/
noncomputable def grad (ψ : M → ℝ) (x : M) : TangentSpace 𝓘(ℝ, E) x :=
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstanceAs (FiniteDimensional ℝ E)
  haveI : CompleteSpace (TangentSpace 𝓘(ℝ, E) x) := FiniteDimensional.complete ℝ _
  (InnerProductSpace.toDual ℝ (TangentSpace 𝓘(ℝ, E) x)).symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ψ x)

/-- `f` is a smooth function on `M` with `Δ f = -a f`, where `Δ = div grad` is the Laplace-Beltrami operator of `M`: for
every smooth real `ψ`, the integral of `⟨grad f, grad ψ⟩ = df (grad ψ)` is `a` times the integral of `ψ f`. (The
integrability clause holds automatically on a compact `M`; it records that the left side is a genuine integral.) -/
structure IsLaplaceEigenfunction {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace M] [BorelSpace M]
    (f : M → 𝕜) (a : ℝ) : Prop where
  smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, 𝕜) ∞ f
  integrable : ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ →
    Integrable (fun x => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, 𝕜) f x (grad E ψ x) : 𝕜)) (vol E M)
  green : ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ →
    ∫ x, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, 𝕜) f x (grad E ψ x) : 𝕜) ∂(vol E M) = a • ∫ x, ψ x • f x ∂(vol E M)

/-- `L²(D)` (with scalars `𝕜`) has an orthogonal basis, normalized here, whose elements are restrictions to `D` of
eigenfunctions of the Laplace-Beltrami operator of `M`. -/
def HasEigenbasis (𝕜 : Type*) [RCLike 𝕜] [MeasurableSpace M] [BorelSpace M] (D : Set M) : Prop :=
  ∃ (ι : Type) (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ((vol E M).restrict D))),
    ∀ i, ∃ (f : M → 𝕜) (a : ℝ), IsLaplaceEigenfunction E f a ∧ b i =ᵐ[(vol E M).restrict D] f

/-- `φ` is an isometry of the Riemannian manifold `M`: a diffeomorphism whose differentials preserve the metric. -/
def IsRiemannianIsometry (φ : Equiv.Perm M) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm ∧
    ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v‖ = ‖v‖

end

/-- `D` tiles `M` by `G` (Definition 1.6 of the paper): the images of `D` under distinct elements of `G` overlap in sets
of measure zero, and all images together cover `M` up to a set of measure zero. -/
def Tiles (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [EMetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (D : Set M) (G : Subgroup (Equiv.Perm M)) : Prop :=
  (∀ φ₁ ∈ G, ∀ φ₂ ∈ G, φ₁ ≠ φ₂ → vol E M (φ₁ '' D ∩ φ₂ '' D) = 0) ∧
    vol E M (⋃ φ ∈ G, φ '' D)ᶜ = 0

/-- Theorem 1.7 of the paper. Let `M` be a compact Riemannian manifold without boundary and let `D ⊂ M` be a set of
positive measure that tiles `M` by a subgroup `G` of the isometries of `M`. Given the spectral theorem for `M`
(hypothesis `spectral`: the space `L²(M)` has an orthonormal basis of eigenfunctions), the space `L²(D)` has an
orthogonal basis of eigenfunctions of the Laplace-Beltrami operator of `M`. -/
theorem main : ∀ (𝕜 : Type*) [RCLike 𝕜]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type*) [EMetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M]
    (spectral : HasEigenbasis E 𝕜 (univ : Set M))
    (G : Subgroup (Equiv.Perm M)) (hG : ∀ φ ∈ G, IsRiemannianIsometry E φ)
    (D : Set M) (hD : MeasurableSet D) (hpos : 0 < vol E M D) (htile : Tiles E D G),
    HasEigenbasis E 𝕜 D := by sorry

end OMA.S_arxiv_1905_07032_c2
