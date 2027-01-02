-- corrects: arxiv-1909.07513
import Mathlib

/-!
Estimation of Wasserstein distances in the Spiked Transport Model: the statistical query lower bound,
https://arxiv.org/abs/1909.07513
Credit: @Harry-Jing

What the source asks. Jonathan Niles-Weed and Philippe Rigollet show that under the spiked transport model (two
distributions on ℝ^d that differ only on a k-dimensional subspace) the Wasserstein distance can be estimated from
polynomially many samples, and they conjecture a statistical-computational gap: any computationally efficient
estimator is bound to suffer from the curse of dimensionality. The conjecture is informal (it is about all efficient
algorithms); the evidence that the paper proves for it is a lower bound for every statistical query algorithm.

What this edition states (a PARTIAL ANSWER to the conjecture, the part that the paper itself settles). It is the
statistical query lower bound of Niles-Weed and Rigollet (the theorem of Section 3.4 for p in [1, 2], and the main
theorem of Section 8 for p = 1): there are universal constants c, a > 0 such that, in every dimension d ≥ 1 and for
every p in [1, 2], any randomized adaptive statistical query algorithm that estimates W_p(μ₁, μ₂) for pairs satisfying
the spiked transport model with k = 1, to accuracy a / √d and with probability at least 2/3, makes at least 2^(c d)
queries to the oracle VSTAT(2^(c d)).

Concentration assumption. The algorithm is only required to succeed on pairs of CENTRED 1-subgaussian distributions.
The paper's theorem names no such assumption (its upper bounds have one). Asking for less from the algorithm makes the
lower bound stronger, and it is needed for a meaningful statement: if the means or the tails were free, W_p would be
unbounded, or changed by a tiny mass far away, and no algorithm at all could succeed, whatever its number of queries.
For centred 1-subgaussian distributions this does not happen: when d is large, the answers of the oracle on
sufficiently many indicator functions determine both distributions up to an exponentially small error in W_p, so that
algorithms with unlimited queries do succeed, and the theorem bounds their number of queries. (For small d, VSTAT(2^(c d))
carries almost no information; this is inherent in the wording of the paper, for any d.)

What the earlier statement got wrong: it was an auxiliary inequality on reciprocal moments (Lemma 8 of Appendix B.1),
used for a different, purely statistical lower bound of the paper, and said nothing on the computational gap.

NOT covered: the conjecture for all computationally efficient estimators (polynomial-time algorithms outside the
statistical query model), which the paper leaves open, and the upper bound of the paper for the Wasserstein projection
pursuit estimator (polynomially many samples suffice when computation is not limited).

Conventions. ℝ^d is EuclideanSpace ℝ (Fin d). A statistical query algorithm with at most q queries is a decision tree
of depth at most q: each node asks for the mean, under the first or under the second distribution, of a measurable
function with values in [0, 1], and the next step may depend on all the earlier answers. A randomized algorithm is a
family of such trees indexed by a probability space of random seeds. An oracle is a function that gives an answer for
each query; the algorithm has to succeed for every oracle that respects the VSTAT tolerance. Success with probability
at least 2/3 is written as: the set of seeds for which the algorithm fails has (outer) measure at most 1/3, so that no
measurability in the seed has to be assumed. W_p is an infimum in [0, ∞], converted to a real number; it is finite for
subgaussian distributions, so no junk value occurs.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace OMA.S_arxiv_1909_07513_c2

/-- The Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The spiked transport model (Section 2.2 of the paper) with a spike of dimension `k`: there are a subspace `U` of
dimension `k`, random variables `X₁, X₂` with values in `U`, and a random variable `Z` with values in the orthogonal
complement of `U` and independent of `(X₁, X₂)`, such that `μ₁` is the law of `X₁ + Z` and `μ₂` the law of `X₂ + Z`. -/
def Spiked {d : ℕ} (k : ℕ) (μ₁ μ₂ : Measure (E d)) : Prop :=
  ∃ (U : Submodule ℝ (E d)) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X₁ X₂ Z : Ω → E d),
    Module.finrank ℝ U = k ∧ IsProbabilityMeasure P ∧
    Measurable X₁ ∧ Measurable X₂ ∧ Measurable Z ∧
    (∀ᵐ ω ∂P, X₁ ω ∈ U) ∧ (∀ᵐ ω ∂P, X₂ ω ∈ U) ∧ (∀ᵐ ω ∂P, Z ω ∈ Uᗮ) ∧
    IndepFun (fun ω => (X₁ ω, X₂ ω)) Z P ∧
    μ₁ = P.map (fun ω => X₁ ω + Z ω) ∧ μ₂ = P.map (fun ω => X₂ ω + Z ω)

/-- A distribution `μ` on `ℝ^d` is centred and `v`-subgaussian (`v` is the variance proxy `σ²`) if for every unit vector
`u` the projection `⟪u, X⟫`, with `X ∼ μ`, has mean `0` and satisfies `𝔼 exp (s ⟪u, X⟫) ≤ exp (v s² / 2)` for all
real `s`. -/
def CentredSubgaussian {d : ℕ} (v : ℝ≥0) (μ : Measure (E d)) : Prop :=
  ∀ u : E d, ‖u‖ = 1 → ∫ x, ⟪u, x⟫ ∂μ = 0 ∧ HasSubgaussianMGF (fun x => ⟪u, x⟫) v μ

/-- The `p`-Wasserstein distance: the infimum of `(∫ ‖x - y‖^p dγ(x, y))^(1/p)` over the couplings `γ` of `μ` and
`ν`, as an element of `[0, ∞]`. -/
noncomputable def wasserstein {d : ℕ} (p : ℝ) (μ ν : Measure (E d)) : ℝ≥0∞ :=
  ⨅ γ ∈ {γ : Measure (E d × E d) | γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν},
    (∫⁻ z, ‖z.1 - z.2‖ₑ ^ p ∂γ) ^ (1 / p)

/-- `O` is a `VSTAT(t)` oracle for the distribution `μ`: on every measurable query `f` with values in `[0, 1]` its
answer is within `max (1/t) √(m (1 - m) / t)` of the mean `m = 𝔼 f(X)`, `X ∼ μ`. -/
def IsVSTAT {d : ℕ} (t : ℝ) (μ : Measure (E d)) (O : (E d → ℝ) → ℝ) : Prop :=
  ∀ f : E d → ℝ, Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
    |O f - ∫ x, f x ∂μ| ≤ max (1 / t) (√((∫ x, f x ∂μ) * (1 - ∫ x, f x ∂μ) / t))

/-- A deterministic adaptive statistical query algorithm on two distributions on `ℝ^d` that makes at most `q` queries
and outputs a real number. `output w` stops with the answer `w`. `ask i f _ _ next` queries the mean of `f` under the
first (`i = 0`) or the second (`i = 1`) distribution and, on the answer `a`, goes on as `next a`. -/
inductive SQAlg (d : ℕ) : ℕ → Type
  | output {q : ℕ} (w : ℝ) : SQAlg d q
  | ask {q : ℕ} (i : Fin 2) (f : E d → ℝ) (hf : Measurable f) (h01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
      (next : ℝ → SQAlg d q) : SQAlg d (q + 1)

/-- The output of a statistical query algorithm when the queries on distribution `i` are answered by `O i`. -/
def SQAlg.run {d : ℕ} (O : Fin 2 → (E d → ℝ) → ℝ) : {q : ℕ} → SQAlg d q → ℝ
  | _, .output w => w
  | _, .ask i f _ _ next => (next (O i f)).run O

/-- The randomized statistical query algorithm `A` (with random seed `ω ∼ P`) estimates `W_p` under the spiked
transport model with `k = 1`, to accuracy `r`, with probability at least `2/3`, using `VSTAT(t)` oracles: for every
pair of centred 1-subgaussian distributions that satisfies the model and all `VSTAT(t)` oracles for the two distributions, the
output is at distance more than `r` from `W_p(μ₁, μ₂)` with probability at most `1/3`. -/
def Estimates {d q : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (A : Ω → SQAlg d q) (p t r : ℝ) : Prop :=
  ∀ μ₁ μ₂ : Measure (E d), Spiked 1 μ₁ μ₂ → CentredSubgaussian 1 μ₁ → CentredSubgaussian 1 μ₂ →
    ∀ O : Fin 2 → (E d → ℝ) → ℝ, IsVSTAT t μ₁ (O 0) → IsVSTAT t μ₂ (O 1) →
      P {ω | r < |(A ω).run O - (wasserstein p μ₁ μ₂).toReal|} ≤ 1 / 3

/-- Statistical query lower bound for the spiked transport model: for universal constants `c, a > 0`, in every
dimension `d ≥ 1` and for every `p ∈ [1, 2]`, a randomized statistical query algorithm that estimates `W_p` under the
spiked transport model with `k = 1` to accuracy `a / √d` with probability at least `2/3` from `VSTAT(2^(c d))`
oracles makes at least `2^(c d)` queries. -/
theorem main : ∃ c a : ℝ, 0 < c ∧ 0 < a ∧
    ∀ d : ℕ, 1 ≤ d → ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
    ∀ (q : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → SQAlg d q),
      Estimates P A p ((2 : ℝ) ^ (c * d)) (a / √d) → (2 : ℝ) ^ (c * d) ≤ q := by sorry

end OMA.S_arxiv_1909_07513_c2
