-- corrects: mo-155757
import Mathlib

/-!
# Comparing upper tails of sums of independent bounded random variables

Source: https://mathoverflow.net/questions/155757

The question allows additional assumptions. For each pair of multipliers we
require the mean to be at least 1 / (L' - L), so the thresholds are separated
by the maximum contribution of one summand. This excludes the small-mean
Bernoulli obstruction and gives an explicit uniform contraction.
-/

namespace OMA.S_mo_155757_c2

open MeasureTheory ProbabilityTheory

theorem main :
    ∀ L L' : ℝ, 1 < L → L < L' →
      0 < 1 / L' ∧ 1 / L' < 1 ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (n : ℕ) (X : Fin n → Ω → ℝ), iIndepFun X μ →
        (∀ i, Measurable (X i)) → (∀ i ω, X i ω ∈ Set.Icc 0 1) →
        let S := fun ω => ∑ i, X i ω
        let u := ∫ ω, S ω ∂μ
        1 / (L' - L) ≤ u →
          μ.real {ω | L' * u < S ω} ≤ (1 / L') * μ.real {ω | L * u < S ω} := by sorry

end OMA.S_mo_155757_c2
