-- corrects: arxiv-2104.09401
import Mathlib

/-!
Simultaneous inference for partial areas under receiver operating curves: efficiency of partial-area against
total-area inference, https://arxiv.org/abs/2104.09401
Credit: @Harry-Jing

What the source asks. M. Wechsung and F. Konietschke conjecture (abstract, Sections 1, 5 and 6.2) that statistical
inference about partial areas under ROC curves is more efficient than inference about the total areas. Their
theoretical evidence (Section 6.2, Power comparison) compares the asymptotic covariance matrix `Sigma_{p,q}` of the
nonparametric partial-area estimator with the matrix `Sigma_{1,0}` of the total-area estimator, because the power of
the contrast tests is governed by the variances `c^T Sigma c`.

What this edition states. It is a PARTIAL answer: it decides the comparison of these asymptotic variances, nothing
more. In the model of the paper (Definitions 1 and 2, with the paper's condition that no marginal distribution
function reaches the value 1):
(1) for every single marker the partial-area estimator has the strictly smaller asymptotic variance (Section 6.2,
    `Delta(i,i) > 0` for `Delta = Sigma_{1,0} - Sigma_{p,q}`; stated there for two markers, here for any number);
(2) for two markers the partial-area variance is strictly smaller for EVERY nonzero contrast if and only if
    `Delta(1,2)^2 < Delta(1,1) Delta(2,2)` (Section 6.2);
(3) this holds for every nonzero contrast of any number of markers when the markers are pairwise independent in both
    populations (the case without dependencies, mentioned in Section 6.2);
(4) without such a restriction the comparison can be reversed: there is a model with two dependent markers, with
    nonempty relevant segments, in which for every limiting sample fraction the partial-area estimator of the
    DIFFERENCE of the two areas has the strictly LARGER asymptotic variance. The paper only says that an indefinite
    `Delta` could occur; the explicit model proving it is ours.
Results (1) and (2) are those of Wechsung and Konietschke, https://arxiv.org/abs/2104.09401, Section 6.2; (3) makes
precise their remark that weak dependence suffices, in the extreme case of independent markers.

What the earlier statement got wrong. It stated only that a partial area is the probability of an ordered pair between
two cutoffs, an elementary Fubini identity which says nothing about efficiency.

What is NOT covered. The matrices are defined by the explicit formula of Theorem 2 of the paper (and the remark after
it for the total area); that theorem, which identifies them as the covariance matrices of the weak limits of the
rescaled estimators, is not proved here. Finite samples, the bootstrap, and the power functions of the maximum tests
(which the paper itself treats only heuristically) are not covered either.

Conventions. Markers are indexed by `Fin k`. `P0` is the joint law of the marker vector of a non-diseased subject, `P1`
that of a diseased subject; the two samples are independent. `l` is the limit in (0,1) of the fraction of non-diseased
subjects (lambda in the paper). Domains of integration are products of the intervals `(a_i, b_i]` of Definition 2 and
Section 6.2 (Theorem 2 prints `[a_i, b_i)`); since the marginals have no atom at `a_i` and `b_i`, this is immaterial.
The covariance formula is taken exactly as printed, also when the marginals have atoms away from the cutoffs. As in the
paper, `a_i < b_i` is not assumed in (1), (2), (3); it holds in the model of (4).
-/

namespace OMA.S_arxiv_2104_09401_c2

open MeasureTheory ProbabilityTheory Set

/-- The law of the `i`-th marker when the marker vector has law `P`. -/
noncomputable def marginal {k : ℕ} (P : Measure (Fin k → ℝ)) (i : Fin k) : Measure ℝ :=
  P.map (fun x => x i)

/-- The generalized quantile `H⁻¹(r) = inf {t | H t ≥ r}` of the distribution function `H` of `μ`. -/
noncomputable def quantile (μ : Measure ℝ) (r : ℝ) : ℝ :=
  sInf {t : ℝ | r ≤ cdf μ t}

/-- The lower cutoff `a_i = F_i⁻¹(1 - p)`, where `p` is the maximal acceptable false positive probability. -/
noncomputable def lowerCut {k : ℕ} (P0 : Measure (Fin k → ℝ)) (p : ℝ) (i : Fin k) : ℝ :=
  quantile (marginal P0 i) (1 - p)

/-- The upper cutoff `b_i = G_i⁻¹(1 - q)`, where `q` is the minimal acceptable true positive probability. -/
noncomputable def upperCut {k : ℕ} (P1 : Measure (Fin k → ℝ)) (q : ℝ) (i : Fin k) : ℝ :=
  quantile (marginal P1 i) (1 - q)

/-- The covariance `cov (B_i(u), B_j(v)) = P(x_i ≤ u, x_j ≤ v) - P(x_i ≤ u) P(x_j ≤ v)` of the limiting Gaussian
process of the marginal empirical distribution functions of a sample with law `P` (Theorem 1 of the paper). -/
noncomputable def bridgeCov {k : ℕ} (P : Measure (Fin k → ℝ)) (i j : Fin k) (u v : ℝ) : ℝ :=
  P.real {x | x i ≤ u ∧ x j ≤ v} - cdf (marginal P i) u * cdf (marginal P j) v

/-- The covariance formula of Theorem 2 of the paper, with domain of integration `I i × I j` for the entry `(i, j)`. -/
noncomputable def asympCov {k : ℕ} (P0 P1 : Measure (Fin k → ℝ)) (l : ℝ) (I : Fin k → Set ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    l⁻¹ * ∫ z in I i ×ˢ I j, bridgeCov P0 i j z.1 z.2 ∂((marginal P1 i).prod (marginal P1 j)) +
    (1 - l)⁻¹ * ∫ z in I i ×ˢ I j, bridgeCov P1 i j z.1 z.2 ∂((marginal P0 i).prod (marginal P0 j))

/-- `Sigma_{p,q}`: the asymptotic covariance matrix of the partial-area estimator. -/
noncomputable def partialCov {k : ℕ} (P0 P1 : Measure (Fin k → ℝ)) (p q l : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  asympCov P0 P1 l (fun i => Ioc (lowerCut P0 p i) (upperCut P1 q i))

/-- `Sigma_{1,0}`: the asymptotic covariance matrix of the total-area estimator. -/
noncomputable def totalCov {k : ℕ} (P0 P1 : Measure (Fin k → ℝ)) (l : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  asympCov P0 P1 l (fun _ => univ)

/-- The asymptotic variance `c^T S c` of the estimator of the contrast `⟨c, θ⟩` when `S` is the asymptotic covariance
matrix of the estimator of `θ`. -/
noncomputable def contrastVar {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (c : Fin k → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * S i j * c j

/-- The standing assumptions: `p, q ∈ (0,1)`; near each cutoff `a_i`, `b_i` both marginal distribution functions are
continuously differentiable, with positive derivative at the cutoff (Definition 2 of the paper); and no marginal
distribution function reaches the value 1 (the condition of Section 6.2). -/
structure Admissible {k : ℕ} (P0 P1 : Measure (Fin k → ℝ)) (p q : ℝ) : Prop where
  p_mem : p ∈ Ioo (0 : ℝ) 1
  q_mem : q ∈ Ioo (0 : ℝ) 1
  smooth : ∀ i, ∀ x ∈ ({lowerCut P0 p i, upperCut P1 q i} : Set ℝ),
    ContDiffAt ℝ 1 (fun t => cdf (marginal P0 i) t) x ∧ 0 < deriv (fun t => cdf (marginal P0 i) t) x ∧
    ContDiffAt ℝ 1 (fun t => cdf (marginal P1 i) t) x ∧ 0 < deriv (fun t => cdf (marginal P1 i) t) x
  lt_one : ∀ i x, cdf (marginal P0 i) x < 1 ∧ cdf (marginal P1 i) x < 1

/-- The comparison of the asymptotic variances of partial-area and total-area inference: smaller for every single
marker; for two markers, smaller for every contrast exactly under the determinant condition; smaller for every
contrast of pairwise independent markers; but larger for the difference of two suitable dependent markers. -/
theorem main :
    (∀ (k : ℕ) (P0 P1 : Measure (Fin k → ℝ)) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] (p q l : ℝ),
      Admissible P0 P1 p q → l ∈ Ioo (0 : ℝ) 1 →
        ∀ i, partialCov P0 P1 p q l i i < totalCov P0 P1 l i i) ∧
    (∀ (P0 P1 : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] (p q l : ℝ),
      Admissible P0 P1 p q → l ∈ Ioo (0 : ℝ) 1 →
        ((∀ c : Fin 2 → ℝ, c ≠ 0 →
            contrastVar (partialCov P0 P1 p q l) c < contrastVar (totalCov P0 P1 l) c) ↔
          (totalCov P0 P1 l - partialCov P0 P1 p q l) 0 1 ^ 2 <
            (totalCov P0 P1 l - partialCov P0 P1 p q l) 0 0 *
              (totalCov P0 P1 l - partialCov P0 P1 p q l) 1 1)) ∧
    (∀ (k : ℕ) (P0 P1 : Measure (Fin k → ℝ)) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] (p q l : ℝ),
      Admissible P0 P1 p q → l ∈ Ioo (0 : ℝ) 1 →
      (∀ i j, i ≠ j → IndepFun (fun x : Fin k → ℝ => x i) (fun x => x j) P0 ∧
        IndepFun (fun x : Fin k → ℝ => x i) (fun x => x j) P1) →
        ∀ c : Fin k → ℝ, c ≠ 0 →
          contrastVar (partialCov P0 P1 p q l) c < contrastVar (totalCov P0 P1 l) c) ∧
    (∃ (P0 P1 : Measure (Fin 2 → ℝ)) (p q : ℝ), IsProbabilityMeasure P0 ∧ IsProbabilityMeasure P1 ∧
      Admissible P0 P1 p q ∧ (∀ i, lowerCut P0 p i < upperCut P1 q i) ∧
      ∀ l ∈ Ioo (0 : ℝ) 1,
        contrastVar (totalCov P0 P1 l) ![1, -1] < contrastVar (partialCov P0 P1 p q l) ![1, -1]) := by sorry

end OMA.S_arxiv_2104_09401_c2
