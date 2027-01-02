-- corrects: oeis-a288225
import Mathlib

/-!
# OEIS A288225（Clark Kimberling）

https://oeis.org/A288225 和 https://oeis.org/A288223 （OEIS Foundation, CC BY-SA 4.0）。

从 00 开始，每轮从左至右作非重叠替换。A288223 取轮数为 3k+2 的极限字，
A288225 记录其中第 n 个 1 的位置，位置和序号均从 1 开始。
主定理同时证明所选有限轮次已有足够的 1，且该位置在以后各轮 3k+2 保持不变。

原猜想的逐项界在前两项失效。本修订给出精确极限，并对每个正整数
判定原严格不等式，保留所有例外下标。
-/

namespace OMA.S_oeis_a288225_c2

open Filter Topology

def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 1 :: 0 :: 0 :: 0 :: step l
  | 1 :: 0 :: l => 0 :: 1 :: 0 :: step l
  | x :: l => x :: step l
  | [] => []

def iter : ℕ → List ℕ
  | 0 => [0, 0]
  | k + 1 => step (iter k)

/-- 在含有至少 n 个 1 的字中寻找第 n 个 1 的位置（n ≥ 1）。 -/
def pos (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: w => if b = 1 then (if n = 1 then 1 else pos (n - 1) w + 1)
              else pos n w + 1

def a (n : ℕ) : ℕ := pos n (iter (3 * n + 2))

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, n ≤ k →
      n ≤ (iter (3 * k + 2)).count 1 ∧ pos n (iter (3 * k + 2)) = a n) ∧
    ∃ m : ℝ, m = (5 + Real.sqrt 5) / 2 ∧ (3.61 ≤ m ∧ m < 3.62) ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
      ∀ n : ℕ, 1 ≤ n →
        ((-1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1) ↔ 3 ≤ n) := by sorry

end OMA.S_oeis_a288225_c2
