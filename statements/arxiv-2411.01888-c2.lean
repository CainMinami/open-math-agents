-- corrects: arxiv-2411.01888
import Mathlib

/-!
The Long Time Limit of Diffusion Means (Till Düsberg, Benjamin Eltzner), https://arxiv.org/abs/2411.01888
Credit: @pankajarm
This is a partial answer: a sufficient condition for the conjecture. The heat kernel is given by its spectral expansion
`p_t(x,y) = ∑ k, exp(-λ_k t) K_k(x,y)` over the distinct eigenvalues `0 = λ_0 < λ_1 < ...`, with `K_0 = 1` and `K_k` the
kernel of the `k`-th eigenspace; the theorem holds for every compact metric space with such an expansion.
Part 1: as `t → ∞` the diffusion mean sets are nonempty and end up in every neighbourhood of the set of maximisers of
`x ↦ E K_1(x, X)`. Part 2: if `ι` maps the space into a sphere of a Euclidean (or Hilbert) space and
`K_1(x,y) = c ⟪ι x, ι y⟫` with `c > 0`, that is, if `ι` is the embedding by the first eigenspace, then this limit set is
the extrinsic mean set of `ι`, for every distribution of `X`.
It is not proved here that the unique embedding of a symmetric space in the conjecture always has this form; that, and
whether every extrinsic mean is a limit of diffusion means, stay open here.
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace OMA.S_arxiv_2411_01888_c2

/-- The heat kernel with eigenvalues `lam k` and eigenspace kernels `K k`. -/
noncomputable def heat {M : Type} (lam : ℕ → ℝ) (K : ℕ → M → M → ℝ) (t : ℝ) (x y : M) : ℝ :=
  ∑' k, Real.exp (-lam k * t) * K k x y

/-- The diffusion `t`-mean set of the distribution `P`. -/
def diffusionMeans {M : Type} [MeasurableSpace M] (lam : ℕ → ℝ) (K : ℕ → M → M → ℝ) (P : Measure M) (t : ℝ) :
    Set M :=
  {x | ∀ z, -∫ y, Real.log (heat lam K t x y) ∂P ≤ -∫ y, Real.log (heat lam K t z y) ∂P}

/-- The extrinsic mean set of `P` for the map `ι`. -/
def extrinsicMeans {M E : Type} [MeasurableSpace M] [NormedAddCommGroup E] (ι : M → E) (P : Measure M) : Set M :=
  {x | ∀ z, ∫ y, ‖ι x - ι y‖ ^ 2 ∂P ≤ ∫ y, ‖ι z - ι y‖ ^ 2 ∂P}

theorem main :
    ∀ (M : Type) [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
      (lam : ℕ → ℝ) (K : ℕ → M → M → ℝ) (B : ℕ → ℝ),
      lam 0 = 0 → StrictMono lam → (∀ x y, K 0 x y = 1) →
      (∀ k, Continuous fun q : M × M => K k q.1 q.2) →
      (∀ k x y, |K k x y| ≤ B k) →
      (∀ t : ℝ, 0 < t → Summable fun k => Real.exp (-lam k * t) * B k) →
      ∀ (P : Measure M) [IsProbabilityMeasure P],
      (∀ U : Set M, IsOpen U → {x | ∀ z, ∫ y, K 1 z y ∂P ≤ ∫ y, K 1 x y ∂P} ⊆ U →
        ∃ T : ℝ, ∀ t ≥ T, (diffusionMeans lam K P t).Nonempty ∧ diffusionMeans lam K P t ⊆ U) ∧
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ι : M → E) (c r : ℝ), 0 < c →
        (∀ x, ‖ι x‖ = r) → (∀ x y, K 1 x y = c * ⟪ι x, ι y⟫) →
        ∀ U : Set M, IsOpen U → extrinsicMeans ι P ⊆ U →
          ∃ T : ℝ, ∀ t ≥ T, (diffusionMeans lam K P t).Nonempty ∧ diffusionMeans lam K P t ⊆ U) := by sorry

end OMA.S_arxiv_2411_01888_c2
