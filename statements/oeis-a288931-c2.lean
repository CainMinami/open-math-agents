-- corrects: oeis-a288931
import Mathlib

/-!
OEIS A288931, Clark Kimberling, https://oeis.org/A288931 and A288929.

用一个数字 d 表示一个 1 及其后直到下一个 1 之前的 d 个 0。
按 A288929 的规则从左到右替换，后面还有 1 时，
100 变成 100110，10 变成 10011，单独的 1 保持不变。
因此间隔替换为 2 ↦ 201，1 ↦ 200，0 ↦ 0。
初始 00 的第二次迭代是 100111000，首个完整间隔为 2。
后续迭代保留并扩展这一前缀。blocks k 的两个分量分别是
2 和 1 经 k 轮间隔替换的结果。第一分量每轮至少加长两项，
所以计算第 n 个 1 的位置时，取第 n 轮的前 n-1 个间隔已经足够。

原文中 m 取所述极限 3/2。修正严格下界并刻画唯一等号情形。
-/

namespace OMA.S_oeis_a288931_c2

open Filter Topology

def blocks : ℕ → List ℕ × List ℕ
  | 0 => ([2], [1])
  | k + 1 =>
    let (u, v) := blocks k
    (u ++ (0 :: v), u ++ (0 :: [0]))

def a (n : ℕ) : ℕ := n + ((blocks n).1.take (n - 1)).sum

theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (3 / 2)) ∧
    ∀ n : ℕ, 1 ≤ n →
      -1 / 2 ≤ 3 / 2 - (a n : ℝ) / n ∧ 3 / 2 - (a n : ℝ) / n < 3 / 2 ∧
      (3 / 2 - (a n : ℝ) / n = -1 / 2 ↔ n = 2) := by sorry

end OMA.S_oeis_a288931_c2
