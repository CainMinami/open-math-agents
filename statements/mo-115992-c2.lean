-- corrects: mo-115992
import Mathlib

namespace OMA.S_mo_115992_c2

/-!
用标准三项递推定义未作 L² 归一化的移位 Legendre 多项式 Pₙ(t)，取 Pₙ(1) = 1。
闭区间上的一致上界也适用于原题开区间上的上确界。
-/

noncomputable def shifted : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => 2*t-1
  | n+2, t => ((2*n+3)*(2*t-1)*shifted (n+1) t -
      ((n:ℝ)+1)*shifted n t)/((n:ℝ)+2)

theorem main : ∀ n m : ℕ, m < n →
    let B : ℝ := (3/4 + (m:ℝ)/((m+1)*(m+2)))/(n+1)
    B < 1/((m:ℝ)+1) ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |∫ t in (0:ℝ)..x, shifted n t * t^m| ≤ B := by sorry

end OMA.S_mo_115992_c2
