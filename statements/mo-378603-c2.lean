-- corrects: mo-378603
import Mathlib

/-!
# 两个平面 Hamiltonian 时间一映射的复合是否总是 Liouville 可积？

原题 https://mathoverflow.net/questions/378603

对标准辛形式 dx ∧ dy，采用 Hamilton 方程 x' = ∂H/∂y，y' = -∂H/∂x。
仅要求从每个初值出发的解存在到时间一。光滑性保证解的唯一性。
按离散 Liouville 可积性的几乎处处函数独立约定，平面上需要一个
微分几乎处处非零的光滑第一积分。只有一个积分时对合条件自动成立。
此约定见 https://pmc.ncbi.nlm.nih.gov/articles/PMC6158379/ 中的 Integrable maps。
仅仅存在某个非常数不变量是更弱的性质。
-/

namespace OMA.S_mo_378603_c2

open MeasureTheory Set
open scoped ContDiff

abbrev Plane := ℝ × ℝ

def IsTimeOne (H : Plane → ℝ) (T : Plane → Plane) : Prop :=
  ∀ p : Plane, ∃ x y : ℝ → ℝ, (x 0, y 0) = p ∧ (x 1, y 1) = T p ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt x (deriv (fun v => H (x t, v)) (y t)) (Icc 0 1) t ∧
      HasDerivWithinAt y (-deriv (fun u => H (u, y t)) (x t)) (Icc 0 1) t

theorem main : ∀ (H₁ H₂ : Plane → ℝ) (T₁ T₂ : Plane → Plane),
    ContDiff ℝ ∞ H₁ → ContDiff ℝ ∞ H₂ →
    IsTimeOne H₁ T₁ → IsTimeOne H₂ T₂ →
    ∃ I : Plane → ℝ, ContDiff ℝ ∞ I ∧
      (∀ p, I (T₂ (T₁ p)) = I p) ∧ (∀ᵐ p ∂volume, fderiv ℝ I p ≠ 0) := by
  sorry

end OMA.S_mo_378603_c2
