-- corrects: oeis-a047800
import Mathlib

/-!
# OEIS A047800

https://oeis.org/A047800 上 Václav Kotešovec 的猜想（2016 年 3 月 10 日）。
沿用 @Dugongue 的方格计数与归一化。原文的 `0.79…` 表示小数展开以
`0.79` 开头，故要求极限属于半开区间 [0.79, 0.80)，不指定后续数字。
-/

namespace OMA.S_oeis_a047800_c2

open Filter Topology

/-- 闭方格 [0,n]² 中整数点到原点的不同平方距离数，包括零。 -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).image fun p => p.1 ^ 2 + p.2 ^ 2).card

theorem main :
    ∃ c : ℝ, 79 / 100 ≤ c ∧ c < 80 / 100 ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ) ^ 2 / Real.sqrt (Real.log n)))
        atTop (𝓝 c) := by
  sorry

end OMA.S_oeis_a047800_c2
