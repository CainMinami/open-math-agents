-- corrects: oeis-a289114
import Mathlib

/-!
# OEIS A289114 中 1 的位置及其渐近斜率

来源 https://oeis.org/A289114 和 https://oeis.org/A289112
（Clark Kimberling，OEIS Foundation，CC BY-SA 4.0）。

原文引入极限 m 后把负数界直接写给正的位置比，显然漏项。
同一作者在同类条目 https://oeis.org/A289018 和 https://oeis.org/A288526
中明确使用 m - a(n)/n。结合互补序列 A289113 的反向单侧界和两列初值，
本版推定此处也应为 m - a(n)/n。保留全部正整数上的严格界，
并独立要求极限存在且其十进制展开以 1.87 开头。

false、true 分别表示 0、1。从左向右作不重叠替换，未匹配的字符原样复制。
用最终稳定的有限前缀定义第 n 个 1 的位置，位置及序号都从 1 开始。
结论同时要求所取位置确实存在于极限词中。
-/

namespace OMA.S_oeis_a289114_c2

open Filter Topology

def step : List Bool → List Bool
  | false :: false :: l => false :: false :: true :: false :: step l
  | false :: true :: l => false :: true :: true :: step l
  | true :: false :: l => false :: false :: true :: step l
  | x :: l => x :: step l
  | [] => []

def iter : ℕ → List Bool
  | 0 => [false, false]
  | k + 1 => step (iter k)

def Position (n p : ℕ) : Prop :=
  ∃ u : List Bool, u.count true + 1 = n ∧ u.length + 1 = p ∧
    ∀ᶠ k in atTop, (u ++ [true]) <+: iter k

noncomputable def a (n : ℕ) : ℕ := sInf {p | Position n p}

theorem main : ∃ m : ℝ, (1.87 ≤ m ∧ m < 1.88) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → Position n (a n) ∧
      -2 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 0 := by sorry

end OMA.S_oeis_a289114_c2
