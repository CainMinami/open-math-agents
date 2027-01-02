-- corrects: mo-247468
import Mathlib

/-!
# Testing the fitted inverse covariance on an independent Gaussian batch

The uniform high-probability claim of MathOverflow 247468 fails already for
d = 1 and population variance 1. For every batch size n+1, we separate the
last observation for convenience. Both batches have the same product law.
In dimension one the Euclidean, infinity and entrywise maximum norms all
reduce to absolute value. The first conclusion identifies the unique optimizer
almost surely. The second gives the small-tolerance limit of its test success
probability, ruling out even a fixed positive uniform lower bound.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace OMA.S_mo_247468_c2

abbrev Batch (n : ℕ) := (Fin n → ℝ) × ℝ

noncomputable def batchLaw (n : ℕ) : Measure (Batch n) :=
  (Measure.pi fun _ : Fin n => gaussianReal 0 1).prod (gaussianReal 0 1)

noncomputable def cov {n : ℕ} (x : Batch n) : ℝ :=
  ((∑ i, (x.1 i)^2) + x.2^2) / ((n : ℝ) + 1)

noncomputable def fit {n : ℕ} (μ : ℝ) (x : Batch n) : ℝ :=
  (1 - μ) / cov x

def Optimal {n : ℕ} (μ : ℝ) (x : Batch n) (w : ℝ) : Prop :=
  |w * cov x - 1| ≤ μ ∧ ∀ v : ℝ, |v * cov x - 1| ≤ μ → |w| ≤ |v|

theorem main : ∀ n : ℕ,
    (∀ᵐ x ∂batchLaw n, ∀ μ : ℝ, 0 < μ → μ < 1 →
      ∀ w : ℝ, Optimal μ x w ↔ w = fit μ x) ∧
    ∀ C : ℝ, 0 < C →
      Tendsto (fun μ : ℝ => ((batchLaw n).prod (batchLaw n))
        {z | |fit μ z.1 * cov z.2 - 1| ≤ C * μ}) (𝓝[>] 0) (𝓝 0) := by
  sorry

end OMA.S_mo_247468_c2
