-- corrects: mo-277956
import Mathlib

/-!
# At what point does exponential integral coincide with exponential?

https://mathoverflow.net/questions/277956

原题询问这个常数是否已有研究。一个早于提问的实例见 Meni Rosenfeld,
*Analysis of Bitcoin Pooled Mining Reward Systems* (2011),
https://arxiv.org/abs/1112.4980 ，附录 B，第 34–35 页。
文中研究比例分配的连续近似模型，给出了临界值 0.4348182… 及其两侧的选择规则。

下面从该模型的期望收益积分出发，证明相对于基准收益 1 的临界点
恰为原方程的唯一正根，并严格验证题中的九位小数。这里的识别只涉及
连续模型，不对离散模型作精确性断言，也不主张存在初等闭式。
-/

namespace OMA.S_mo_277956_c2

/-- 指数积分。 -/
noncomputable def E1 (x : ℝ) : ℝ := ∫ t in Set.Ioi x, Real.exp (-t) / t

/-- Rosenfeld 连续模型的收益倍数。已有工作量为 x，剩余工作量 t 服从单位指数分布。 -/
noncomputable def amplification (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) / (x + t)

theorem main :
    ∃ x₀ : ℝ, 0 < x₀ ∧ 0.434818204 < x₀ ∧ x₀ < 0.4348182045 ∧
      E1 x₀ = Real.exp (-x₀) ∧ amplification x₀ = 1 ∧
      ∀ x : ℝ, 0 < x →
        (E1 x = Real.exp (-x) ↔ x = x₀) ∧
        amplification x = Real.exp x * E1 x ∧
        (1 < amplification x ↔ x < x₀) ∧
        (amplification x < 1 ↔ x₀ < x) ∧
        x * E1 x ≤ x₀ * E1 x₀ := by sorry

end OMA.S_mo_277956_c2
