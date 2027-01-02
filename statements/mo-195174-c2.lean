-- corrects: mo-195174
import Mathlib

/-!
原题 https://mathoverflow.net/questions/195174 最后一问允许任意 Lebesgue 可测靶集。
以单位圆群表示模 1 的区间，序列下标 n 对应原题中的正整数 n + 1。
这里刻画只凭各集测度就能保证几乎处处无限次命中的充要条件。
无限次命中等价于原题的示性函数之和发散。判据也适用于单调序列，
例如测度 1 / (n + 1) 的和发散，但不能保证所有这样的靶集序列都满足结论。
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.S_mo_195174_c2

theorem main : ∀ ψ : ℕ → ℝ≥0∞, (∀ n, ψ n ≤ 1) →
    ((∀ A : ℕ → Set (AddCircle (1 : ℝ)),
        (∀ n, NullMeasurableSet (A n) volume) →
        (∀ n, volume (A n) = ψ n) →
        ∀ᵐ α ∂volume, ∃ᶠ n in atTop, (n + 1 : ℕ) • α ∈ A n) ↔
      ¬ Tendsto ψ atTop (𝓝 0)) := by sorry

end OMA.S_mo_195174_c2
