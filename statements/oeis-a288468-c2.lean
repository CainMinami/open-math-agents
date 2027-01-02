-- corrects: oeis-a288468
import Mathlib

/-!
# A288468 中 1 的位置和渐近比值

原题见 Clark Kimberling 的 https://oeis.org/A288468 和 https://oeis.org/A288466 。
原条目把极限写作 1.76…，但 1 不相邻，且互补序列 A288467 自身猜测的是 1.56…。
这里保留 1 的位置，将首位推定为 2，猜测区间为 [2.76, 2.77)。
例如第 11 次迭代有 6664 个字符、2406 个 1，二者之比约为 2.76974。

按原程序从左到右同时替换，未配对的 0 保留。偶数次和奇数次迭代的开头不同，
按原条目所取的第 11 次迭代及公布的数据，使用奇数次子列。
要求每个正整数 n 对应的第 n 个 1 的位置最终稳定，位置从 1 开始计数。
-/

namespace OMA.S_oeis_a288468_c2

open Filter Topology

def step : List Bool → List Bool
  | false :: false :: l => false :: true :: false :: true :: step l
  | true :: l => false :: true :: false :: step l
  | false :: l => false :: step l
  | [] => []

def iter : ℕ → List Bool
  | 0 => [false, false]
  | k + 1 => step (iter k)

/-- 在有限字 w 中，第 n 个 1 出现在位置 p。 -/
def position (w : List Bool) (n p : ℕ) : Prop :=
  ∃ u v : List Bool, w = u ++ true :: v ∧ u.count true + 1 = n ∧ u.length + 1 = p

theorem main : ∃ a : ℕ → ℕ,
    (∀ n : ℕ, 1 ≤ n → ∀ᶠ k : ℕ in atTop, position (iter (2 * k + 1)) n (a n)) ∧
    ∃ m : ℝ, (2.76 ≤ m ∧ m < 2.77) ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
      ∀ n : ℕ, 1 ≤ n → -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1 := by
  sorry

end OMA.S_oeis_a288468_c2
