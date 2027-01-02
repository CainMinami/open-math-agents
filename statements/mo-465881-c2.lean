-- corrects: mo-465881
import Mathlib

/-!
MathOverflow 465881 asks for the transition density or another useful
stochastic property. We give an increment distribution bound and an almost
sure lower bound on long-run speed, strictly above the input drift.
The maximum defining the regulator includes zero and all ordered time pairs.
-/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OMA.S_mo_465881_c2

def trailing (X Z : ℝ≥0 → ℝ) (b : ℝ) : Prop :=
  Z 0 = 0 ∧ ∀ t, IsGreatest
    (insert 0 {r : ℝ | ∃ i n : ℝ≥0, i ≤ n ∧ n ≤ t ∧ r = b + Z i - X n})
    (Z t - X t)

theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B Z : ℝ≥0 → Ω → ℝ) (μ : ℝ) (σ : ℝ≥0) (b : ℝ),
    IsBrownianReal B P → 0 < μ → 0 < σ → b < 0 →
    (∀ t, AEMeasurable (Z t) P) →
    (∀ᵐ ω ∂P, trailing (fun t => σ * B t ω + μ * (t : ℝ)) (Z · ω) b) →
    (∀ s h : ℝ≥0, ∀ x : ℝ,
      P {ω | Z (s + h) ω - Z s ω ≤ x} ≤
        gaussianReal (μ * (h : ℝ)) (σ ^ 2 * h) {y | max b y ≤ x}) ∧
    (let v := ∫ y, max b y ∂gaussianReal μ (σ ^ 2)
     μ < v ∧ ∀ᵐ ω ∂P, ∀ c : ℝ, μ < c → c < v →
       ∀ᶠ t : ℝ≥0 in atTop, c * (t : ℝ) < Z t ω) := by sorry

end OMA.S_mo_465881_c2
