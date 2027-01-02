-- corrects: mo-275306
import Mathlib

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace OMA.S_mo_275306_c2

/-!
来源 https://mathoverflow.net/questions/275306

对二阶平稳过程，v 是共同方差，ρ 是按滞后定义的自相关函数。
允许 ρ(k) 渐近等于 C k^(-α)，因此也包括精确幂律。
采用部分和标准差的对数增长率定义 Hurst 指数。
-/

noncomputable def partialVariance {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  Var[∑ i ∈ Finset.range n, X i; μ]

def HasHurstExponent {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (H : ℝ) : Prop :=
  Tendsto (fun n : ℕ => Real.log (partialVariance μ X n) / (2 * Real.log n))
    atTop (𝓝 H)

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (ρ : ℕ → ℝ) (m v C α : ℝ),
    (∀ i, MemLp (X i) 2 μ) →
    (∀ i, ∫ ω, X i ω ∂μ = m) →
    0 < v → (∀ i, Var[X i; μ] = v) →
    (∀ i k, cov[X i, X (i + k); μ] / v = ρ k) →
    0 < C → 0 < α → α < 1 →
    Tendsto (fun k : ℕ => ρ k / (k : ℝ) ^ (-α)) atTop (𝓝 C) →
    Tendsto (fun n : ℕ => partialVariance μ X n / (n : ℝ) ^ (2 - α))
      atTop (𝓝 (2 * v * C / ((1 - α) * (2 - α)))) ∧
    HasHurstExponent μ X (1 - α / 2) := by
  sorry

end OMA.S_mo_275306_c2
