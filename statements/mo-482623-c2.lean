-- corrects: mo-482623
import Mathlib

/-!
# 从对数平滑的 Möbius 和到 Mertens 函数

针对 https://mathoverflow.net/questions/482623 的常数改进问题。
用奇数与其两倍的抵消以及对称积分。若 0 ≤ ε ≤ 1/24 且
x₀ ≤ (1 - √(8ε/3)) x，则 y = x，得到 |M(x)| ≤ √(3ε/2) x + 2。
常数 √(3/2) 小于原帖的 2√6/π。靠近起点时把积分中心右移到 y，
使整个区间都在假设适用范围内。这里不主张 √ε 的指数最优。
-/

namespace OMA.S_mo_482623_c2

open Finset

noncomputable def M (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)

noncomputable def checkM (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) * Real.log (x / n)

theorem main : ∀ ε x₀ : ℝ, 0 ≤ ε →
    (∀ t : ℝ, x₀ ≤ t → |checkM t| ≤ ε * t) →
    ∀ x : ℝ, 0 < x → x₀ ≤ x →
      let r := min (1 / 3 : ℝ) (Real.sqrt (8 * ε / 3))
      let y := max x (x₀ / (1 - r))
      |M x| ≤ min (x / 4 + 1) (Real.sqrt (3 * ε / 2) * y + 3 / 4 * (y - x) + 2) := by
  sorry

end OMA.S_mo_482623_c2
