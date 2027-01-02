-- corrects: mo-335726
import Mathlib

/-!
Does this property of probability distributions have a name? https://mathoverflow.net/questions/335726
Credit: @pankajarm
Background result on the question's property for probability measures μ on [0, ∞) with F(x) = μ([0, x]):
μ is q-thick when F(x) > x^q for all x in (0, c), for some c > 0. (1) A q-thick μ has E[X^(-s)] = ∞ for every s > q
(the negative moment is a lower integral with values in [0, ∞], and 0^(-s) = ∞). (2) q-thick implies q'-thick for
q' ≥ q, and q-thick forces q > 0. (3) The uniform law on [0, 1] is q-thick exactly when q > 1, and the point mass at 0
exactly when q > 0. Whether the property has an established name, which is what the question asks, is not covered.
-/

namespace OMA.S_mo_335726_c2

open MeasureTheory Set

/-- The question's `q`-thick left tail, with `F x = μ [0, x]` (here `μ (-∞, x]`, as `μ` lives on `[0, ∞)`). -/
def Thick (μ : Measure ℝ) (q : ℝ) : Prop := ∃ c > 0, ∀ x : ℝ, 0 < x → x < c → x ^ q < μ.real (Iic x)

theorem main :
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (q s : ℝ), μ (Iio 0) = 0 → Thick μ q → q < s →
      ∫⁻ x, ENNReal.ofReal x ^ (-s) ∂μ = ⊤) ∧
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (q q' : ℝ), Thick μ q → q ≤ q' → 0 < q ∧ Thick μ q') ∧
    (∀ q : ℝ, Thick (volume.restrict (Icc 0 1)) q ↔ 1 < q) ∧
    (∀ q : ℝ, Thick (Measure.dirac 0) q ↔ 0 < q) := by sorry

end OMA.S_mo_335726_c2
