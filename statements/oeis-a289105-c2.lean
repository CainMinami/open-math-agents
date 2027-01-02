-- corrects: oeis-a289105
import Mathlib

/-!
# A289105 的零位置与黄金比

出处为 Clark Kimberling 的 https://oeis.org/A289105 和 https://oeis.org/A289104
（OEIS Foundation，CC BY-SA 4.0）。原猜想的严格下界在前两项均取等号，
故明确保留这两项，从第三项起要求严格下界。极限和所有正指标的严格上界不变。

用 false 表示 0，true 表示 1。按原条目的 StringReplace 从左到右处理不重叠的
00、01、10。遇到 11 只复制首位，末尾未配对的位原样保留。用有限迭代中最终
稳定的第 n 个零的位置定义 a(n)，序号与位置均从 1 开始。
-/

namespace OMA.S_oeis_a289105_c2

open Filter Topology

def tick : Option Bool → Bool → Option Bool × List Bool
  | none, b => (some b, [])
  | some false, false => (none, [false, false, true, false])
  | some false, true => (none, [false, true, true])
  | some true, false => (none, [false, false, false])
  | some true, true => (some true, [true])

def pass (p : Option Bool) : List Bool → List Bool
  | [] => p.toList
  | b :: w => (tick p b).2 ++ pass (tick p b).1 w

def iter : ℕ → List Bool
  | 0 => [false, false]
  | k + 1 => pass none (iter k)

/-- 从 0 编号查找零，返回从 1 编号的位置。只在零足够多时使用其值。 -/
def nthZero : ℕ → List Bool → ℕ
  | _, [] => 0
  | 0, false :: _ => 1
  | n + 1, false :: w => nthZero n w + 1
  | n, true :: w => nthZero n w + 1

noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ᶠ k in atTop, nthZero (n - 1) (iter k) = m}

theorem main :
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 ((1 + Real.sqrt 5) / 2)) ∧
    a 1 = 1 ∧ a 2 = 2 ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℝ) / n < (1 + Real.sqrt 5) / 2) ∧
    (∀ n : ℕ, 3 ≤ n → 1 < (a n : ℝ) / n) := by sorry

end OMA.S_oeis_a289105_c2
