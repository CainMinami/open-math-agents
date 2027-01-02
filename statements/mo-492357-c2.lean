-- corrects: mo-492357
import Mathlib

/-!
# 非负次鞅的小球概率估计

MathOverflow 492357 的第二问，https://mathoverflow.net/questions/492357 。

沿用父版允许常数依赖于过程的量词次序。取阈值 a ≥ 1，排除仅利用零点原子
和任意小的正阈值推翻估计的情形。对非负过程，这与在所有正阈值处使用
C (1 + a) / √n 等价（允许调整常数）。第一问单独询问依概率趋于无穷。
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_492357_c2

theorem main : ∀ {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ),
    Submartingale X ℱ μ →
    (∀ n, ∀ᵐ ω ∂μ, 0 ≤ X n ω) →
    (∃ K : ℝ, ∀ n, ∀ᵐ ω ∂μ, |X (n + 1) ω - X n ω| ≤ K) →
    (∃ v > (0 : ℝ), ∀ n, ∀ᵐ ω ∂μ, v ≤ condVar (ℱ n) (X (n + 1) - X n) μ ω) →
    ∃ C > (0 : ℝ), ∀ n : ℕ, 0 < n → ∀ a : ℝ, 1 ≤ a →
      μ.real {ω | X n ω < a} < C * a / Real.sqrt n := by
  sorry

end OMA.S_mo_492357_c2
