-- corrects: mo-247468-c2
import Mathlib

/-!
# High-probability generalization bound for the inverse-covariance estimator

Source: https://mathoverflow.net/questions/247468

The original MathOverflow question asks for conditions on the sample size `n`,
dimension `d`, tolerance `μ`, and covariance matrix `Σ` under which an estimator
`W` obtained by solving, for each `i = 1, ..., d`,
  `min_{w_i} ‖w_i‖₂` subject to `‖w_iᵀ Σ̂₁ - e_iᵀ‖_∞ ≤ μ`
on the first half of `2n` i.i.d. `N(0, Σ)` samples satisfies a high-probability
bound `‖W Σ̂₂ - I‖_max ≤ C μ` on the independent second half `Σ̂₂`, for a generic
constant `C`.

The first formalization (`mo-247468`) only stated a deterministic one-dimensional
identity for the training problem without any probability space or second sample.
The second edition (`mo-247468-c2`) only established a one-dimensional negative
limit as `μ → 0+` at fixed `n` and `Σ = 1`, showing that a uniform-in-`μ` bound
cannot hold, but did not provide conditions on `n, d, μ, Σ` or prove a
multivariate high-probability guarantee.

This edition (`mo-247468-c3`) states the full `d`-dimensional problem for `2n`
i.i.d. `N(0, Σ)` observations split into two halves `Σ̂₁` and `Σ̂₂`, with an
arbitrary symmetric positive definite covariance matrix `Σ` satisfying spectral
bounds `0 < lmin I ⪯ Σ ⪯ lmax I`. Under the explicit conditions
`n ≥ 8 (d log 9 + log(4 / δ))` and
`μ ≥ 2 (lmax / lmin) √(8 (d log 9 + log(4 / δ)) / n)`,
with probability at least `1 - δ` the row-wise optimization problem on `Σ̂₁`
admits a unique optimal matrix `W`, and `‖W Σ̂₂ - I‖_max ≤ 3 μ`.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace OMA.S_mo_247468_c3

/-- The joint law of `2 * n` i.i.d. centered `d`-dimensional Gaussian vectors with covariance `S`. -/
noncomputable def sampleLaw (d n : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    Measure (Fin (2 * n) → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin (2 * n) => multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S

/-- Sample covariance matrix of the first `n` observations. -/
noncomputable def sampleCov1 {d n : ℕ} (X : Fin (2 * n) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k =>
    (∑ m : Fin n,
      (X ⟨m.1, by have := m.isLt; omega⟩).ofLp j *
      (X ⟨m.1, by have := m.isLt; omega⟩).ofLp k) / (n : ℝ)

/-- Sample covariance matrix of the last `n` observations. -/
noncomputable def sampleCov2 {d n : ℕ} (X : Fin (2 * n) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k =>
    (∑ m : Fin n,
      (X ⟨n + m.1, by have := m.isLt; omega⟩).ofLp j *
      (X ⟨n + m.1, by have := m.isLt; omega⟩).ofLp k) / (n : ℝ)

/-- Euclidean (`ℓ₂`) norm on `Fin d → ℝ`. -/
noncomputable def l2Norm {d : ℕ} (w : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin d, (w j) ^ 2)

/-- Feasibility of row `i` for the constraint `‖wᵀ S - eᵢᵀ‖_∞ ≤ μ`. -/
def IsFeasibleRow {d : ℕ} (μ : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (w : Fin d → ℝ) : Prop :=
  ∀ j : Fin d, |(w ᵥ* S) j - (if i = j then (1 : ℝ) else 0)| ≤ μ

/-- Optimality of row `i`: `w` minimizes `‖w‖₂` subject to `‖wᵀ S - eᵢᵀ‖_∞ ≤ μ`. -/
def IsOptimalRow {d : ℕ} (μ : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (w : Fin d → ℝ) : Prop :=
  IsFeasibleRow μ S i w ∧ ∀ v : Fin d → ℝ, IsFeasibleRow μ S i v → l2Norm w ≤ l2Norm v

/-- A matrix `W` whose `i`-th row solves the `i`-th optimization problem. -/
def IsOptimalMatrix {d : ℕ} (μ : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ i : Fin d, IsOptimalRow μ S i (W i)

/-- Entrywise maximum norm `‖M‖_max = max_{i,j} |M_{i,j}|`. -/
noncomputable def maxNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ⨆ p : Fin d × Fin d, |M p.1 p.2|

theorem main :
    ∀ (d n : ℕ), 0 < d → 0 < n →
    ∀ (S : Matrix (Fin d) (Fin d) ℝ), S.PosDef →
    ∀ (lmin lmax : ℝ), 0 < lmin →
      (∀ v : Fin d → ℝ, lmin * (∑ i, (v i) ^ 2) ≤ v ⬝ᵥ S *ᵥ v) →
      (∀ v : Fin d → ℝ, v ⬝ᵥ S *ᵥ v ≤ lmax * (∑ i, (v i) ^ 2)) →
    ∀ (δ μ : ℝ), 0 < δ → δ < 1 →
      (8 : ℝ) * ((d : ℝ) * Real.log 9 + Real.log (4 / δ)) ≤ (n : ℝ) →
      2 * (lmax / lmin) * Real.sqrt (8 * ((d : ℝ) * Real.log 9 + Real.log (4 / δ)) / (n : ℝ)) ≤ μ →
    ENNReal.ofReal (1 - δ) ≤
      sampleLaw d n S
        {X | (∃! W : Matrix (Fin d) (Fin d) ℝ, IsOptimalMatrix μ (sampleCov1 X) W) ∧
             ∀ W : Matrix (Fin d) (Fin d) ℝ, IsOptimalMatrix μ (sampleCov1 X) W →
               maxNorm (W * sampleCov2 X - 1) ≤ 3 * μ} := by
  sorry

end OMA.S_mo_247468_c3
