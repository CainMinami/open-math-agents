-- corrects: oeis-a288222
import Mathlib

/-!
# A288222 的极限与单侧误差

来源为 Clark Kimberling 的 https://oeis.org/A288222 和 https://oeis.org/A288220 。

原条目把严格下界和严格上界都印成了 0，无法据此确定作者拟写的上界。
本修订保留极限猜想及严格正的误差，给出精确极限和可证明的最优统一上界
m - 1（首项取等），并加强为随 n 衰减的严格上界 m / n。

A288220 取迭代次数为 3k + 1 的极限。用稳定前缀刻画 A288222 的第 n + 1 项：
前缀 p 恰含 n 个 1，紧接着的字母是 1，故其从 1 开始计数的位置为 p.length + 1。
同时断言这样的前缀从 k = n 起就已稳定。序列的下标 0 不参与结论。
-/

namespace OMA.S_oeis_a288222_c2

open Filter Topology

/-- 从左到右作一轮不重叠替换。 -/
def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 1 :: 0 :: 0 :: 0 :: step l
  | 1 :: 0 :: l => 0 :: 1 :: 0 :: step l
  | x :: l => x :: step l
  | [] => []

def iter : ℕ → List ℕ
  | 0 => [0, 0]
  | n + 1 => step (iter n)

noncomputable def m : ℝ := (5 + Real.sqrt 5) / 2

theorem main : ∃ a : ℕ → ℕ,
    (∀ n : ℕ, ∃ p : List ℕ, p.count 1 = n ∧ a (n + 1) = p.length + 1 ∧
      ∀ k : ℕ, n ≤ k → ∃ q : List ℕ, iter (3 * k + 1) = p ++ 1 :: q) ∧
    a 1 = 1 ∧ (3.61 ≤ m ∧ m < 3.62) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → 0 < m - (a n : ℝ) / n ∧
      m - (a n : ℝ) / n ≤ m - 1 ∧ m - (a n : ℝ) / n < m / n := by
  sorry

end OMA.S_oeis_a288222_c2
