-- corrects: mo-319719
import Mathlib

/-!
# 调和数与算法性能的平衡点

给定正实数 c，从下标 a 开始，只需搜索到 max a ⌈c⌉₊。
该区间内绝对误差最小的任一下标都是全局最优的，且有精确解时必给出精确解。
取 a = 0 包含 H₀，取 a = 1 则只考虑正整数。

https://mathoverflow.net/questions/319719
-/

namespace OMA.S_mo_319719_c2

theorem main : ∀ c : ℝ, 0 < c → ∀ a : ℕ,
    let s := Finset.Icc a (max a ⌈c⌉₊)
    let err := fun k : ℕ => |(harmonic k : ℝ) - c / ((k : ℝ) + 1)|
    (∃ k ∈ s, ∀ j ∈ s, err k ≤ err j) ∧
    ∀ k ∈ s, (∀ j ∈ s, err k ≤ err j) →
      (∀ n : ℕ, a ≤ n → err k ≤ err n) ∧
      ((∃ n : ℕ, a ≤ n ∧ (harmonic n : ℝ) = c / ((n : ℝ) + 1)) ↔
        (harmonic k : ℝ) = c / ((k : ℝ) + 1)) := by sorry

end OMA.S_mo_319719_c2
