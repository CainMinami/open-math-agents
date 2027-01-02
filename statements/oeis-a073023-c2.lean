-- corrects: oeis-a073023
import Mathlib

/-!
OEIS A073023，Benoit Cloitre，https://oeis.org/A073023

按条目中的 PARI 程序逐项计数。List.range n 的下标加一恰好遍历 1 到 n。
由于 x ≥ 1 且有候选项时 n ≥ 1，故 n^x ≥ 1，自然数减法不会截断。
条件 (n^x - 1) % x = 0 等价于 n^x ≡ 1 [MOD x]，包含 x = 1。

原题的同余定义与此一致。为核查评审提出的疑问，证明文件逐项核对
条目公布的全部 88 项，并计算至第 102 项。保留原猜想的严格界和实数指数。
-/

namespace OMA.S_oeis_a073023_c2

def a (n : ℕ) : ℕ :=
  ((List.range n).map fun i =>
    let x := i + 1
    if (n ^ x - 1) % x = 0 then 1 else 0).sum

def partialSum (n : ℕ) : ℕ :=
  ((List.range n).map fun i => a (i + 1)).sum

theorem main : ∀ n : ℕ, 100 < n →
    (n : ℝ) ^ ((3 : ℝ) / 2) < (partialSum n : ℝ) := by sorry

end OMA.S_oeis_a073023_c2
