-- corrects: oeis-a002414
import Mathlib

/-!
# OEIS A002414 的普通生成函数

https://oeis.org/A002414 所列的生成函数是多项式序列的标准恒等式。
条目中 Plouffe 于 1992 年提出该公式的记载只说明历史来源。
这里形式化一个常规计算，不主张解决了开放问题。

八角锥数从 n = 1 开始。公式在 n = 0 时给出零，故补入常数项
不改变原级数。在 ℚ 上作形式幂级数运算，(1 - X)^4 的常数项为 1，
因此下式等价于普通生成函数 X(1 + 5X)/(1 - X)^4。
-/

namespace OMA.S_oeis_a002414_c2

def a (n : ℕ) : ℚ := (n : ℚ) * (n + 1) * (2 * n - 1) / 2

theorem main :
    PowerSeries.mk a * (1 - PowerSeries.X) ^ 4 =
      (PowerSeries.X : PowerSeries ℚ) * (1 + 5 * PowerSeries.X) := by sorry

end OMA.S_oeis_a002414_c2
