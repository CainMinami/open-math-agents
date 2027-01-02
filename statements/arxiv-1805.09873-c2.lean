-- corrects: arxiv-1805.09873
import Mathlib

/-!
# Exact invariances of the finite-sample likelihood ratio statistic for concave regression

Source: https://arxiv.org/abs/1805.09873
Credit: @pankajarm; the statistic and the conjecture are due to Charles R. Doss.

Doss conjectures that the likelihood ratio statistic for testing the value of a concave regression
function at a point is asymptotically pivotal. This is a partial, background result: it proves the
exact finite-sample invariances behind that expectation. With `K` the concave value vectors on the
design `x` and `K₀` those vanishing at the null index `k₀`, the statistic
`lrStat = inf over K₀ of ‖y - s‖² - inf over K of ‖y - s‖²` (the Gaussian statistic times `σ²`)
is nonnegative, unchanged when an affine function vanishing at `x k₀` is added to the data, and
multiplied by `c²` when the data are scaled by `c > 0`. So it does not depend on the linear part of
the regression function, and depends on the noise level only through the factor `σ²` removed by the
normalization. The asymptotic pivotality (the limit distribution and its independence of the
curvature) is not covered.
-/

namespace OMA.S_arxiv_1805_09873_c2

abbrev Sample (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Value vectors of concave functions on the design points `x` (secant slope inequalities). -/
def concaveValues {n : ℕ} (x : Fin n → ℝ) : Set (Sample n) :=
  {r | ∀ i j k, i < j → j < k →
    (r j - r i) * (x k - x j) ≥ (r k - r j) * (x j - x i)}

/-- The least residual sum of squares over a set of fits. -/
noncomputable def minRSS {n : ℕ} (y : Sample n) (K : Set (Sample n)) : ℝ :=
  sInf ((fun s => ‖y - s‖ ^ 2) '' K)

/-- The likelihood ratio statistic (times `σ²`) for the null hypothesis that the regression
function vanishes at the design point `x k₀`. -/
noncomputable def lrStat {n : ℕ} (x : Fin n → ℝ) (k₀ : Fin n) (y : Sample n) : ℝ :=
  minRSS y (concaveValues x ∩ {r | r k₀ = 0}) - minRSS y (concaveValues x)

theorem main : ∀ (n : ℕ) (x : Fin (n + 1) → ℝ), StrictMono x → ∀ (k₀ : Fin (n + 1))
    (y : Sample (n + 1)),
    0 ≤ lrStat x k₀ y ∧
    (∀ (ℓ : Sample (n + 1)) (a b : ℝ), (∀ i, ℓ i = a + b * x i) → ℓ k₀ = 0 →
      lrStat x k₀ (y + ℓ) = lrStat x k₀ y) ∧
    (∀ c : ℝ, 0 < c → lrStat x k₀ (c • y) = c ^ 2 * lrStat x k₀ y) := by
  sorry

end OMA.S_arxiv_1805_09873_c2
