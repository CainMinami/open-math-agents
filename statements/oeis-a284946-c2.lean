-- corrects: oeis-a284946
import Mathlib

/-!
OEIS A284946, Clark Kimberling, https://oeis.org/A284946 (CC BY-SA 4.0).
原文的 2 + √2 与第二项 3 冲突。保留两端严格界，求出所有可行斜率。
A284944 从 0 开始迭代，false 表示 0，true 表示 1。
由于 0 的像以 0 开头，各次迭代都是后续迭代的前缀。
每个字母的像至少含一个 1，长度至少翻倍，所以第 n 次迭代足以读取第 n 个 1。
-/

namespace OMA.S_oeis_a284946_c2

def sigma : Bool → List Bool
  | false => [false, true]
  | true => [true, true, true, false]

def word : ℕ → List Bool
  | 0 => [false]
  | k + 1 => (word k).flatMap sigma

/-- 从 1 起算的位置，参数 k 为跳过的 1 的个数。 -/
def pos : List Bool → ℕ → ℕ
  | [], _ => 0
  | false :: w, k => pos w k + 1
  | true :: _, 0 => 1
  | true :: w, k + 1 => pos w k + 1

def a (n : ℕ) : ℕ := pos (word n) (n - 1)

theorem main : ∀ r : ℝ, (∀ n : ℕ, 1 ≤ n →
    -1 < (n : ℝ) * r - a n ∧ (n : ℝ) * r - a n < 3) ↔ r = Real.sqrt 2 := by sorry

end OMA.S_oeis_a284946_c2
