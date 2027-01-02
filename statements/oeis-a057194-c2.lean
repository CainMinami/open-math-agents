-- corrects: oeis-a057194
import Mathlib

/-!
# OEIS A057194 与 A216151

原始条目
* https://oeis.org/A057194
* https://oeis.org/A216151

第一项结论完整保留 Jon Perry 对所有 n > 1 的比较猜想。
第二项结论将 Charles R. Greathouse IV 在两个条目中给出的双指数增长观察精确化，
并加强比较，证明两列的增长常数严格有序。对数误差趋于零，等价于两列分别与
exp(A ρ^n)、exp(B ρ^n) 的比值趋于一。
-/

namespace OMA.S_oeis_a057194_c2

open Filter Topology

/-- 从下标 1 开始，前两项为 1 和 t，下标 0 不参与递推。 -/
def seq (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => t
  | n + 3 => (∏ k : Fin (n + 2), seq t (k + 1)) * ∑ k : Fin (n + 2), seq t (k + 1)

/-- A057194 在 n = 1 处按递推式得到第二项 1 * 1。 -/
def a := seq 1

/-- A216151 指定第二项为 2。 -/
def b := seq 2

/-- 黄金分割比的平方。 -/
noncomputable def ρ : ℝ := (3 + Real.sqrt 5) / 2

theorem main :
    (∀ n : ℕ, 1 < n → a n < b n) ∧
    ∃ A B : ℝ, 0 < A ∧ A < B ∧
      Tendsto (fun n : ℕ => Real.log (a n) - A * ρ ^ n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => Real.log (b n) - B * ρ ^ n) atTop (𝓝 0) := by
  sorry

end OMA.S_oeis_a057194_c2
