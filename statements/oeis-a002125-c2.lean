-- corrects: oeis-a002125
import Mathlib

/-!
# OEIS A002125 的普通生成函数

https://oeis.org/A002125 在公式栏列出了 Ilya Gutkovskiy 给出的生成函数。
这里从 https://oeis.org/A002124 中 MacMahon 的递推和 A002125 的卷积定义推导该公式。
原条目提及 Goldbach 猜想是为了说明研究背景。
-/

namespace OMA.S_oeis_a002125_c2

/-- A002124 统计和为 n 的奇素数有序分拆。空分拆计一次，非空时按首项 p 分类。 -/
def f : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ p ∈ Finset.range (n + 2),
      if hp : p.Prime ∧ 3 ≤ p then f (n + 1 - p) else 0
termination_by n => n
decreasing_by omega

/-- A002125 是 A002124 与自身的卷积。 -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), f k * f (n - k)

/-- 每个奇素数 p 贡献一项 X^p。 -/
noncomputable def oddPrimeSeries : PowerSeries ℚ :=
  PowerSeries.mk fun p => if p.Prime ∧ 3 ≤ p then 1 else 0

theorem main :
    PowerSeries.mk (fun n => (a n : ℚ)) = ((1 - oddPrimeSeries) ^ 2)⁻¹ := by sorry

end OMA.S_oeis_a002125_c2
