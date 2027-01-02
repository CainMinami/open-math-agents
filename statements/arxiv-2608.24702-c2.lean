-- corrects: arxiv-2608.24702
import Mathlib

/-!
On the equivalence of Sobolev norms in infinite dimensions, https://arxiv.org/abs/2608.24702
Credit: @Harry-Jing

What the source asks: whether, for every integrability exponent `p ∈ [1, ∞)` and every order `k ≥ 2`, the full
Malliavin--Sobolev norm `‖F‖_p + ∑_{j=1}^k ‖D^j F‖_p` is bounded by a constant, depending only on `p` and `k`, times
the graph norm `‖F‖_p + ‖D^k F‖_p` of the highest Malliavin derivative. The case `p = 1`, `k ≥ 3` had been left open
by Addona, Muratori and Rossi and is the problem that the paper settles.

What this edition states: the question itself with its positive answer. It is the Hilbert-valued
Malliavin--Sobolev norm equivalence theorem of Zhouzhe Wang, arXiv:2608.24702 version 1, last section (that
manuscript has since been merged into arXiv:2602.04136), for all `p ∈ [1, ∞)` and all `k ≥ 2` at once, so the formerly
open case `p = 1`, `k ≥ 3` is included. The constant is chosen after `p` and `k` and before the Hilbert spaces, the
probability space, the isonormal process and the random variable.

What the earlier statement got wrong: it stated only an auxiliary identity in finite dimensions, namely that the
Hilbert--Schmidt norm of the next derivative is the root of the sum of the squares of the norms of the coordinate
derivatives; no Gaussian measure, no Malliavin derivative and no norm equivalence occurred in it.

What is NOT covered: the other main theorem of the paper, on open convex subsets of `ℓ²`; explicit values of the
constant; the (formal) passage from smooth cylindrical random variables to the completions.

Conventions. `H` and `V` are arbitrary real Hilbert spaces (separability, assumed in the paper, is not needed). A
smooth cylindrical random variable is `F = f (W h₁, …, W h_m)` where `f : ℝ^m → V` is `C^∞` and `f` and all its
derivatives have at most polynomial growth (`Function.HasTemperateGrowth`); this contains the finite sums
`∑ F_l v_l` of the paper. Its `j`-th Malliavin derivative is
`D^j F = ∑_{i₁, …, i_j} h_{i₁} ⊗ ⋯ ⊗ h_{i_j} ⊗ (∂_{i₁} ⋯ ∂_{i_j} f) (W h₁, …, W h_m)`, an element of `H^{⊗ j} ⊗ V`, and
its norm there is written out through the inner product
`⟪h₁ ⊗ ⋯ ⊗ h_j ⊗ v, g₁ ⊗ ⋯ ⊗ g_j ⊗ w⟫ = ⟪h₁, g₁⟫ ⋯ ⟪h_j, g_j⟫ ⟪v, w⟫`. The `L^p` norms are Mathlib's `eLpNorm`, with
values in `[0, ∞]`.
-/

namespace OMA.S_arxiv_2608_24702_c2

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

/-- `W = (W h)_{h ∈ H}` is an isonormal Gaussian process over the real Hilbert space `H` on the probability space
`(Ξ, P)`: a centered (jointly) Gaussian family with `𝔼[W h * W g] = ⟪h, g⟫`. -/
structure IsIsonormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ξ : Type*} [MeasurableSpace Ξ] (W : H → Ξ → ℝ) (P : Measure Ξ) : Prop where
  /-- every finite subfamily is jointly Gaussian -/
  gaussian : IsGaussianProcess W P
  /-- every `W h` is centered -/
  mean_zero : ∀ h : H, ∫ ω, W h ω ∂P = 0
  /-- the covariance is the inner product of `H` -/
  covariance : ∀ h g : H, ∫ ω, W h ω * W g ω ∂P = ⟪h, g⟫

/-- The data of a smooth cylindrical `V`-valued random variable `f (W h₁, …, W h_m)`. -/
structure Cylindrical (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- the number of Gaussian coordinates -/
  m : ℕ
  /-- the directions `h₁, …, h_m` -/
  h : Fin m → H
  /-- the function `f : ℝ^m → V` -/
  f : EuclideanSpace ℝ (Fin m) → V
  /-- `f` is `C^∞` and `f` and all its derivatives have at most polynomial growth -/
  smooth : Function.HasTemperateGrowth f

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Ξ : Type*} [MeasurableSpace Ξ]

/-- The Gaussian vector `(W h₁, …, W h_m)`. -/
def Cylindrical.coords (F : Cylindrical H V) (W : H → Ξ → ℝ) (ω : Ξ) : EuclideanSpace ℝ (Fin F.m) :=
  WithLp.toLp 2 (fun i => W (F.h i) ω)

/-- The random variable `F = f (W h₁, …, W h_m)`. -/
def Cylindrical.eval (F : Cylindrical H V) (W : H → Ξ → ℝ) (ω : Ξ) : V :=
  F.f (F.coords W ω)

/-- The mixed partial derivative `∂_{i₁} ⋯ ∂_{i_j} f` at the point `x`. -/
noncomputable def Cylindrical.partialDeriv (F : Cylindrical H V) {j : ℕ} (i : Fin j → Fin F.m)
    (x : EuclideanSpace ℝ (Fin F.m)) : V :=
  iteratedFDeriv ℝ j F.f x (fun a => EuclideanSpace.single (i a) (1 : ℝ))

/-- The norm in `H^{⊗ j} ⊗ V` of the `j`-th Malliavin derivative
`D^j F = ∑_i h_{i₁} ⊗ ⋯ ⊗ h_{i_j} ⊗ (∂_{i₁} ⋯ ∂_{i_j} f) (W h₁, …, W h_m)` at the sample point `ω`. -/
noncomputable def Cylindrical.normD (F : Cylindrical H V) (W : H → Ξ → ℝ) (j : ℕ) (ω : Ξ) : ℝ :=
  Real.sqrt (∑ i : Fin j → Fin F.m, ∑ i' : Fin j → Fin F.m,
    (∏ a : Fin j, ⟪F.h (i a), F.h (i' a)⟫) *
      ⟪F.partialDeriv i (F.coords W ω), F.partialDeriv i' (F.coords W ω)⟫)

/-- The full Malliavin--Sobolev norm `‖F‖_p + ∑_{j=1}^k ‖D^j F‖_p`. -/
noncomputable def Cylindrical.fullNorm (F : Cylindrical H V) (W : H → Ξ → ℝ) (P : Measure Ξ)
    (k : ℕ) (p : ℝ) : ℝ≥0∞ :=
  eLpNorm (F.eval W) (ENNReal.ofReal p) P
    + ∑ j ∈ Finset.Icc 1 k, eLpNorm (F.normD W j) (ENNReal.ofReal p) P

/-- The graph norm `‖F‖_p + ‖D^k F‖_p` of the `k`-th Malliavin derivative. -/
noncomputable def Cylindrical.graphNorm (F : Cylindrical H V) (W : H → Ξ → ℝ) (P : Measure Ξ)
    (k : ℕ) (p : ℝ) : ℝ≥0∞ :=
  eLpNorm (F.eval W) (ENNReal.ofReal p) P + eLpNorm (F.normD W k) (ENNReal.ofReal p) P

end

universe u v w

/-- Malliavin--Sobolev norm equivalence for every `p ∈ [1, ∞)` and every `k ≥ 2`, with a constant that depends only on
`p` and `k`. -/
theorem main : ∀ p : ℝ, 1 ≤ p → ∀ k : ℕ, 2 ≤ k → ∃ K : ℝ≥0,
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (Ξ : Type w) [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
      (W : H → Ξ → ℝ), IsIsonormal W P → ∀ F : Cylindrical H V,
        F.graphNorm W P k p ≤ F.fullNorm W P k p ∧
        F.fullNorm W P k p ≤ (K : ℝ≥0∞) * F.graphNorm W P k p := by sorry

end OMA.S_arxiv_2608_24702_c2
