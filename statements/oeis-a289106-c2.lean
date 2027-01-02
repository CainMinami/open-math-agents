-- corrects: oeis-a289106
import Mathlib

/-!
# OEIS A289106，A289104 中 1 的位置

来源 https://oeis.org/A289106 和 https://oeis.org/A289104
（Clark Kimberling，2017，OEIS Foundation，CC BY-SA 4.0）。

原猜想的上界在第四项失效，因为第四个 1 在第 17 位。这里保留该项的精确值，
把严格双边界的起点改为第五项，极限保持不变。字母 false 和 true 分别代表 0 和 1。
用有限迭代中第 n 个 1 的位置最终稳定来定义序列，同时断言这些位置对每个正整数都存在。
-/

namespace OMA.S_oeis_a289106_c2

open Filter Topology

/-- 自左向右作一次不重叠替换。遇到 11 时只复制第一个 1，末尾的单字母照抄。 -/
def step : List Bool → List Bool
  | false :: false :: xs => false :: false :: true :: false :: step xs
  | false :: true :: xs => false :: true :: true :: step xs
  | true :: false :: xs => false :: false :: false :: step xs
  | true :: true :: xs => true :: step (true :: xs)
  | xs => xs

def iter : ℕ → List Bool
  | 0 => [false, false]
  | k + 1 => step (iter k)

/-- 序号和位置均从 1 开始。对所有充分大的 k，位置 p 处是 1，之前恰有 n-1 个 1。 -/
def Position (n p : ℕ) : Prop :=
  ∀ᶠ k in atTop, ∃ u v : List Bool, iter k = u ++ true :: v ∧
    u.count true + 1 = n ∧ u.length + 1 = p

theorem main : ∃ a : ℕ → ℕ, (∀ n : ℕ, 1 ≤ n → Position n (a n)) ∧
    a 4 = 17 ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 ((3 + Real.sqrt 5) / 2)) ∧
    ∀ n : ℕ, 5 ≤ n →
      1 + (1 + Real.sqrt 5) / 2 < (a n : ℝ) / n ∧ (a n : ℝ) / n < 4 := by sorry

end OMA.S_oeis_a289106_c2
