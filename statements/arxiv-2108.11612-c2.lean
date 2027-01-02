-- corrects: arxiv-2108.11612
import Mathlib

/-!
On the equivalence of Sobolev norms in Malliavin spaces, https://arxiv.org/abs/2108.11612
Credit: @Harry-Jing

SOURCE. Addona, Muratori and Rossi ask whether the graph norm of the k-th Malliavin derivative,
`‖F‖_{G(k,q)} = ‖F‖_{L^q} + ‖D^k F‖_{L^q}`, and the full Sobolev norm
`‖F‖_{D(k,q)} = (‖F‖^q_{L^q} + ∑_{l=1}^k ‖D^l F‖^q_{L^q})^{1/q}`, are equivalent on the smooth random variables of an
isonormal Gaussian process over a Hilbert space H of arbitrary (possibly infinite) dimension. They settle q = 1, k = 2
(Corollary 2.3 (i)), and write that for q = 1 and every k at least 3 the question remains open, even for
real-valued F.

THIS EDITION states the answer to that question: for q = 1 and EVERY k at least 1 (so all the cases k at least 3
left open there are included) the two norms are equivalent, with a constant that depends on k only: not on H or its
dimension, not on the space V of values, not on the process. It is the question itself for the exponent q = 1, with its
true answer (yes).

WHOSE RESULT. The open case q = 1, k at least 3 was answered affirmatively by Zhouzhe Wang: the abstract of his preprint
https://arxiv.org/abs/2608.24702 (August 2026) announces the equivalence for all exponents in [1, ∞) and all k at least
2. That preprint was later withdrawn because it was merged into Wang, Yu, Zhang, Zhang and Zhao, Sobolev spaces in
infinite dimensions, https://arxiv.org/abs/2602.04136, whose introduction (version 3) says that its dimension-free
estimates solve the case of exponent 1. The proof submitted with this statement is self-written: like theirs it subtracts
a polynomial and iterates an L^1 Poincare inequality, but it bounds the polynomial part by an elementary rotation
argument.

WHAT THE EARLIER STATEMENT GOT WRONG. It was the textbook formula for the absolute moments of a standard Gaussian
variable, which says nothing about norms of Malliavin derivatives.

NOT COVERED. The exponents q in (1, ∞), where the equivalence is known since Meyer and Sugita (and Theorem 2.1 of the
source gives explicit constants), and any explicit value of the constant for q = 1.

CONVENTIONS. H and V are real Hilbert spaces; separability, assumed in the source, is not needed. A smooth random
variable is `F = f (W h_1, ..., W h_m)` with `h_1, ..., h_m` orthonormal in H (the source notes that this is no loss of
generality) and `f : ℝ^m → V` smooth, all of whose derivatives have at most polynomial growth. This contains the
source's class of finite sums `∑ F_j v_j` with scalar smooth `F_j` and `v_j` in V. Since the tensors
`h_{i_1} ⊗ ... ⊗ h_{i_l}` are orthonormal, the norm of `D^l F` in the l-th Hilbert tensor power of H, tensored with
V, is the square root of the sum of the squared norms of the partial derivatives of `f` of order l at
`(W h_1, ..., W h_m)`. All expectations are Bochner integrals; the statement includes that they are finite.
-/

namespace OMA.S_arxiv_2108_11612_c2

open MeasureTheory ProbabilityTheory

/-- `W` is an isonormal Gaussian process over `H` on the probability space `(Ω, P)`: a centred (jointly) Gaussian
family of real random variables indexed by `H` with `E[W g * W h] = ⟨g, h⟩`. -/
structure IsIsonormal {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (W : H → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- All finite-dimensional laws are Gaussian. -/
  gaussian : IsGaussianProcess W P
  /-- The process is centred. -/
  centred : ∀ h : H, ∫ ω, W h ω ∂P = 0
  /-- The covariance is the inner product of `H`. -/
  covariance : ∀ g h : H, ∫ ω, W g ω * W h ω ∂P = inner ℝ g h

/-- The data of a smooth `V`-valued random variable `F = f (W h_1, ..., W h_m)`: an orthonormal family
`h_1, ..., h_m` in `H` and a smooth function `f : ℝ^m → V` which, together with all its derivatives, has at most
polynomial growth. -/
structure SmoothRV (H V : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] where
  /-- The number of Gaussian variables that `F` depends on. -/
  m : ℕ
  /-- The directions. -/
  h : Fin m → H
  /-- They are orthonormal. -/
  orthonormal : Orthonormal ℝ h
  /-- The function representing `F`. -/
  f : EuclideanSpace ℝ (Fin m) → V
  /-- `f` is smooth and each of its iterated derivatives has at most polynomial growth. -/
  smooth : Function.HasTemperateGrowth f

namespace SmoothRV

variable {H V Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- The random vector `(W h_1, ..., W h_m)`. -/
def vec (F : SmoothRV H V) (W : H → Ω → ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin F.m) :=
  WithLp.toLp 2 (fun a => W (F.h a) ω)

/-- The random variable `F = f (W h_1, ..., W h_m)` itself. -/
def toFun (F : SmoothRV H V) (W : H → Ω → ℝ) (ω : Ω) : V :=
  F.f (F.vec W ω)

/-- The coefficient (a vector of `V`) of `h_{i_1} ⊗ ... ⊗ h_{i_l}` in the `l`-th Malliavin derivative `D^l F`: the
partial derivative `∂^l f / ∂x_{i_1} ... ∂x_{i_l}` at `(W h_1, ..., W h_m)`. -/
noncomputable def derivCoeff (F : SmoothRV H V) (W : H → Ω → ℝ) (l : ℕ) (i : Fin l → Fin F.m) (ω : Ω) : V :=
  iteratedFDeriv ℝ l F.f (F.vec W ω) (fun a => EuclideanSpace.single (i a) (1 : ℝ))

/-- The norm of `D^l F` in the Hilbert space `H^{⊗ l} ⊗ V`, as a real random variable. -/
noncomputable def derivNorm (F : SmoothRV H V) (W : H → Ω → ℝ) (l : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (∑ i : Fin l → Fin F.m, ‖F.derivCoeff W l i ω‖ ^ 2)

/-- The graph norm `‖F‖_{L^1} + ‖D^k F‖_{L^1}` of the `k`-th Malliavin derivative. -/
noncomputable def graphNorm [MeasurableSpace Ω] (F : SmoothRV H V) (W : H → Ω → ℝ) (P : Measure Ω) (k : ℕ) : ℝ :=
  (∫ ω, ‖F.toFun W ω‖ ∂P) + ∫ ω, F.derivNorm W k ω ∂P

/-- The full Sobolev norm `‖F‖_{L^1} + ∑_{l=1}^k ‖D^l F‖_{L^1}`. -/
noncomputable def fullNorm [MeasurableSpace Ω] (F : SmoothRV H V) (W : H → Ω → ℝ) (P : Measure Ω) (k : ℕ) : ℝ :=
  (∫ ω, ‖F.toFun W ω‖ ∂P) + ∑ l ∈ Finset.Icc 1 k, ∫ ω, F.derivNorm W l ω ∂P

end SmoothRV

/-- For every `k ≥ 1` there is a constant `C`, depending on `k` only, such that for all real Hilbert spaces `H` and
`V`, every isonormal Gaussian process `W` over `H` and every smooth `V`-valued random variable `F` of `W`, the
`L^1`-norms of `F` and of all its Malliavin derivatives are finite, and
`‖F‖_{G(k,1)} ≤ ‖F‖_{D(k,1)} ≤ C ‖F‖_{G(k,1)}`. -/
theorem main : ∀ k : ℕ, 1 ≤ k →
    ∃ C : ℝ, ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : H → Ω → ℝ), IsIsonormal W P → ∀ F : SmoothRV H V,
        Integrable (F.toFun W) P ∧ (∀ l : ℕ, Integrable (F.derivNorm W l) P) ∧
        F.graphNorm W P k ≤ F.fullNorm W P k ∧
        F.fullNorm W P k ≤ C * F.graphNorm W P k := by sorry

end OMA.S_arxiv_2108_11612_c2
