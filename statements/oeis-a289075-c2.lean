-- corrects: oeis-a289075
import Mathlib

/-!
# OEIS A289075 — A289074 中零的位置

来源 https://oeis.org/A289075 和 https://oeis.org/A289074
（Clark Kimberling, OEIS Foundation, CC BY-SA 4.0）。

从 00 开始，每轮从左到右做不重叠替换，无法匹配时复制当前位。
false 表示 0，true 表示 1。用所有充分晚的迭代共有的前缀刻画极限词。
第 n 个零之前恰有 n - 1 个零，位置从 1 开始计数。

原猜想的严格上界等价于 a(n) > n。开头的 00 使前两项都取等号，
故修正版明确要求这两项取等号，其余项保留严格上界。
下界仍对每个正整数成立，极限的十进制前缀仍为 1.94。
-/

namespace OMA.S_oeis_a289075_c2

open Filter Topology

def step : List Bool → List Bool
  | false :: false :: w => false :: false :: true :: false :: step w
  | false :: true :: w => false :: true :: true :: step w
  | true :: false :: w => true :: false :: false :: step w
  | x :: w => x :: step w
  | [] => []

def iter : ℕ → List Bool
  | 0 => [false, false]
  | k + 1 => step (iter k)

def ZeroPosition (n p : ℕ) : Prop :=
  ∃ u : List Bool, u.count false + 1 = n ∧ u.length + 1 = p ∧
    ∀ᶠ k in atTop, (u ++ [false]) <+: iter k

theorem main : ∃ (a : ℕ → ℕ) (m : ℝ),
    (∀ n : ℕ, 1 ≤ n → ZeroPosition n (a n)) ∧
    (1.94 ≤ m ∧ m < 1.95) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n →
      -1 < m - (a n : ℝ) / n ∧
      (n ≤ 2 → m - (a n : ℝ) / n = -1 + m) ∧
      (3 ≤ n → m - (a n : ℝ) / n < -1 + m) := by sorry

end OMA.S_oeis_a289075_c2
