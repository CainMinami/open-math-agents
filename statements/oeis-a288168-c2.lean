-- corrects: oeis-a288168
import Mathlib

/-!
# A288168 的零位次与渐近比值

来源为 Clark Kimberling 的 https://oeis.org/A288168 和 https://oeis.org/A288167
（OEIS Foundation, CC BY-SA 4.0）。沿用父题 oeis-a288168 的逐轮替换规则。

原条目只猜测双边不等式。为解释其中的常数，本修订另加一个加强结论，
即 a(n)/n 收敛到 6/5。第一项条件要求每个正整数 n 对应的零位次在所有
足够长的迭代中稳定，直接确定了从 1 起算的序列，无需假设无限词存在。
-/

namespace OMA.S_oeis_a288168_c2

/-- 从左至右作一次不重叠替换，未配对的零原样保留。 -/
def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 0 :: 0 :: 1 :: 0 :: step l
  | 1 :: l => 0 :: 0 :: 0 :: step l
  | x :: l => x :: step l
  | [] => []

def iter : ℕ → List ℕ
  | 0 => [0, 0]
  | k + 1 => step (iter k)

/-- 从第 n+2 轮起，位置 a(n) 处是零，且其前面恰有 n-1 个零。 -/
def Positions (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, n + 2 ≤ k →
    ∃ u v : List ℕ, iter k = u ++ 0 :: v ∧ u.count 0 + 1 = n ∧ u.length + 1 = a n

open Filter in
theorem main : ∃ a : ℕ → ℕ, Positions a ∧
    (∀ n : ℕ, 1 ≤ n → -1 < 6 / 5 - (a n : ℝ) / n ∧ 6 / 5 - (a n : ℝ) / n < 1) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (nhds (6 / 5)) := by sorry

end OMA.S_oeis_a288168_c2
