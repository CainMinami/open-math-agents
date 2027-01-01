-- corrects: mo-262924
import Mathlib

/-!
MathOverflow 262924, https://mathoverflow.net/questions/262924

考虑单指数情形 a = 1，普通部分已知恒为 1。指数部分的前 k 个系数
已知为零，因此解析因子 x^k H(x) 的第 k 个系数就是 H(0)。
要求 H 在整条实轴实解析，展开在零点附近收敛。

每次可指定任意精度 n，得到绝对误差至多 1/(n+1) 的有理数。
允许算法一次看到该精度下整个正半轴的数据。只要求对每个合法输入，
输出由某个有限精度以内的数据决定，精度上限可以依赖输入。
这涵盖会停机的自适应有限查询，也涵盖固定精度的全函数观测。
-/

namespace OMA.S_mo_262924_c2

abbrev Pos := {x : ℝ // 0 < x}
abbrev Oracle := ℕ → Pos → ℚ

noncomputable def signal (k : ℕ) (H : ℝ → ℝ) (x : Pos) : ℝ :=
  1 + Real.exp (-1 / x.val) * (x.val ^ k * H x.val)

def Valid (k : ℕ) (H : ℝ → ℝ) (q : Oracle) : Prop :=
  AnalyticOnNhd ℝ H Set.univ ∧
    ∀ n x, |(q n x : ℝ) - signal k H x| ≤ 1 / ((n : ℝ) + 1)

theorem main : ∀ k : ℕ, ¬ ∃ A : Oracle → ℝ,
    (∀ H q, Valid k H q → ∃ m : ℕ, ∀ G r, Valid k G r →
      (∀ n ≤ m, ∀ x, q n x = r n x) → A q = A r) ∧
    (∀ H q, Valid k H q → |A q - H 0| ≤ 1 / 4) := by sorry

end OMA.S_mo_262924_c2
