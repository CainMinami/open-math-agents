-- corrects: mo-433664
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace OMA.S_mo_433664_c2

/-!
MathOverflow 433664
https://mathoverflow.net/questions/433664/does-the-time-of-maximum-of-a-diffusion-process-admit-a-continuous-density

这里把连续性理解为在整个闭区间 [0,T] 上连续，允许密度在区间外另行取值。
在开区间 (0,T) 上的局部连续性是另一个问题。
-/

noncomputable section

/-- 等距剖分上的左端点和，分别累加漂移项与 Itô 项。 -/
def leftSum {Ω : Type} (W X : ℝ≥0 → Ω → ℝ) (μ σ : ℝ → ℝ)
    (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  let h := t / (n : ℝ≥0)
  ∑ i ∈ Finset.range n,
    (μ (X (i * h) ω) * (h : ℝ) +
      σ (X (i * h) ω) * (W (((i : ℝ≥0) + 1) * h) ω - W (i * h) ω))

/-- 在 (W,X) 的联合自然滤过下，W 的未来增量独立于过去。
对连续适应过程，用左端点和依概率收敛表述积分形式的 SDE，初值为零。 -/
def Solves {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (W X : ℝ≥0 → Ω → ℝ) (μ σ : ℝ → ℝ) : Prop :=
  (∀ t, Measurable (X t)) ∧
  (∀ᵐ ω ∂P, Continuous (X · ω)) ∧
  (∀ᵐ ω ∂P, X 0 ω = 0) ∧
  (∀ s, IndepFun (fun ω t ↦ W (s + t) ω - W s ω)
    (fun ω (i : Iic s) ↦ (W i ω, X i ω)) P) ∧
  ∀ t, TendstoInMeasure P (leftSum W X μ σ t) atTop (X t)

/-- ξ 在 [0,T] 内几乎处处是唯一的最大值时刻。 -/
def UniqueMaximumTime {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ξ : Ω → ℝ≥0) : Prop :=
  ∀ᵐ ω ∂P, ξ ω ≤ T ∧ (∀ s ≤ T, X s ω ≤ X (ξ ω) ω) ∧
    ∀ s ≤ T, X s ω = X (ξ ω) ω → s = ξ ω

/-- 以实数上的 Lebesgue 测度为基准，要求存在一个在闭区间上连续的密度版本。 -/
def ContinuousDensity {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ≥0) (ξ : Ω → ℝ≥0) : Prop :=
  ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 (T : ℝ)) ∧ (∀ x ∈ Icc 0 (T : ℝ), 0 ≤ f x) ∧
    P.map (fun ω ↦ (ξ ω : ℝ)) =
      (volume.restrict (Icc 0 (T : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (f x))

/-- 原问题的否定答案。给定标准布朗运动和任意正时限，存在满足原假设的
扩散过程，其唯一最大时刻的分布没有在整个 [0,T] 上连续的密度。 -/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P → (∀ t, Measurable (W t)) →
      ∀ T : ℝ≥0, 0 < T →
        ∃ (μ σ : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ≥0),
          (∃ K, LipschitzWith K μ) ∧ (∃ K, LipschitzWith K σ) ∧
          (∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ σ x) ∧ Solves P W X μ σ ∧
          Measurable ξ ∧ UniqueMaximumTime P X T ξ ∧ ¬ ContinuousDensity P T ξ := by
  sorry

end
end OMA.S_mo_433664_c2
