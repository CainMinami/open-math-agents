-- corrects: mo-106051
import Mathlib

/-!
Expected value of sum of first k out of N weighted Gaussian Random Variables, https://mathoverflow.net/questions/106051
Credit: @pankajarm
Partial answer: for N independent normal variables X_i with common mean mu and variances v_i, `main` gives the
distribution of the largest one (the case k = 1, weight 1): P(max_i X_i <= c) is the product of the normal
distribution functions at c, so P(max_i X_i > c) is one minus that product, and for c = mu and positive
variances this probability is exactly 1 - 2^(-N). Independence is assumed. The case k >= 2 is not covered.
The earlier statement records that without independence the marginal laws do not determine this probability;
the question asks for the probability itself.
-/

namespace OMA.S_mo_106051_c2

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem main :
    ∀ (N : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (μ : ℝ) (v : Fin N → ℝ≥0) (X : Fin N → Ω → ℝ),
      (∀ i, HasLaw (X i) (gaussianReal μ (v i)) P) → iIndepFun X P →
      (∀ c : ℝ, P {ω | ∀ i, X i ω ≤ c} = ∏ i, gaussianReal μ (v i) (Set.Iic c)) ∧
      (∀ c : ℝ, P {ω | ∃ i, c < X i ω} = 1 - ∏ i, gaussianReal μ (v i) (Set.Iic c)) ∧
      ((∀ i, v i ≠ 0) → P {ω | ∃ i, μ < X i ω} = 1 - (1 / 2) ^ N) := by
  sorry

end OMA.S_mo_106051_c2
