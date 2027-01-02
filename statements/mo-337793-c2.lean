-- corrects: mo-337793
import Mathlib

/-!
# 实数幂序列模 1 收敛的递推刻画

对任意 |α| > 1 的实数，模 1 收敛指在圆群 ℝ/ℤ 中收敛，极限可以是任意点。
从整数 p 和 q 出发，按最近整数递推生成数列，再取前 n 项之和 u n。
判据要求其绝对值趋于无穷，倍增比趋于 1，且一步误差 u (n+1) - α * u n 有实极限。
N 表示舍去的初始项数。判据不涉及 α 的幂。

每对整数至多给出一个候选底数，因为前后两项部分和之比必趋于 α。
此刻画不判定所有满足条件的 |α| 是否都是 Pisot 数。

原题 https://mathoverflow.net/questions/337793
-/

namespace OMA.S_mo_337793_c2

open Filter Topology

noncomputable def steps (p q : ℤ) : ℕ → ℤ
  | 0 => p
  | 1 => q
  | n + 2 => round (((steps p q (n + 1) : ℝ) ^ 2) / (steps p q n : ℝ))

noncomputable def sums (p q : ℤ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (steps p q i : ℝ)

theorem main : ∀ (α : ℝ) (_ : 1 < |α|),
    (∃ x : UnitAddCircle, Tendsto (fun n : ℕ => (↑(α ^ n) : UnitAddCircle)) atTop (𝓝 x)) ↔
    ∃ (p q : ℤ) (N : ℕ), let u := sums p q
      Tendsto (fun n => |u n|) atTop atTop ∧
      Tendsto (fun n => u (2 * n + N) / (u n) ^ 2) atTop (𝓝 1) ∧
      ∃ L : ℝ, Tendsto (fun n => u (n + 1) - α * u n) atTop (𝓝 L) := by sorry

end OMA.S_mo_337793_c2
