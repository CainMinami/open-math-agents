-- corrects: oeis-a295089
import Mathlib

/-!
# OEIS A295089 与 A131649

https://oeis.org/A295089 提出从 n = 2 起的移位恒等式。
这里按 https://oeis.org/A131649 第一段 Mathematica 程序的逐项规则
解释 A131649。该规则已见于 2007 年初版，早于 2013 年的 Stephan 猜想。
参见 https://oeis.org/history?seq=A131649&start=10 。

原程序对奇数阶 3, 5, …, 31 制表，后续程序延至 91。这里将同一规则
用于所有奇数阶。条目未说明如何判定两种边着色相同，按旋转与反射
取商在七边形上得到 18，与条目的 16 不符。本题只断言数列间的关系。
-/

namespace OMA.S_oeis_a295089_c2

/-- A131649 的下标从 3 开始。程序的变量 m 是环的阶数。
用有理数保留原式中的负项与精确除法。 -/
def a131649 (k : ℕ) : ℚ :=
  let m := 2 * k - 3
  if m = 3 then (m : ℚ) + 1
  else if m = 5 then (m : ℚ) + 3
  else (13 - 5 * (m : ℚ)) / 2 + 3 / 4 * ((m : ℚ) - 1) ^ 2

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ((3 * n ^ 2 + n + 3 : ℕ) : ℚ) = a131649 (n + 3) + 1 := by
  sorry

end OMA.S_oeis_a295089_c2
