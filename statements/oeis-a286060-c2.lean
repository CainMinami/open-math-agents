-- corrects: oeis-a286060
import Mathlib

/-!
# OEIS A286060 的极限与双边界

Clark Kimberling, https://oeis.org/A286060 与 https://oeis.org/A286059
（OEIS Foundation, CC BY-SA 4.0）。

保留从 1 开始的零位次和字符位置。原猜想的下界在前两项均失效，
因为 a(1) = 1、a(2) = 2。本修订要求证明极限，并对所有正整数精确判定
原双边界何时成立。参见 On hiccup sequences with more than two gaps
（arXiv:2612.07657，推论 6 和 11）。

每轮从左到右同时替换不重叠的 00 和 1，单独的 0 原样保留。
用有限迭代中第 n 个零的位置的最终稳定值定义 a(n)。
-/

namespace OMA.S_oeis_a286060_c2

open Filter Topology

def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 0 :: 0 :: 1 :: step l
  | 1 :: l => 0 :: 1 :: 1 :: step l
  | x :: l => x :: step l
  | [] => []

def iter : ℕ → List ℕ
  | 0 => [0, 0]
  | k + 1 => step (iter k)

/-- 从左起读到第 n 个零时的字符数。若零不足 n 个，则读完整个词。 -/
def zeroPos : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, n =>
    if x = 0 then
      if n = 1 then 1 else zeroPos xs (n - 1) + 1
    else zeroPos xs n + 1

/-- 对正整数 n，A286060(n) 是 A286059 中第 n 个零的位置。 -/
noncomputable def a (n : ℕ) : ℕ :=
  limUnder atTop (fun k : ℕ => zeroPos (iter k) n)

theorem main : ∃ m : ℝ, (2.24 ≤ m ∧ m < 2.25) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n →
      ((-1 < (a n : ℝ) / n - m ∧ (a n : ℝ) / n - m < 2) ↔ 3 ≤ n) := by
  sorry

end OMA.S_oeis_a286060_c2
