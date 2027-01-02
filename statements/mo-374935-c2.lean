-- corrects: mo-374935
import Mathlib

/-!
MathOverflow 374935 的向量空间例子。实 Banach 空间 L¹(ℝ) 中，
峰值固定为 1 的 Cauchy 核以正有理数 q 为半高半宽。
其范数遍历 π 的所有正有理数倍。核的定义不依赖 π。
-/
namespace OMA.S_mo_374935_c2

open MeasureTheory

theorem main : ∀ q : ℚ, 0 < q →
    ∃ f : ℝ →₁[volume] ℝ,
      (∀ᵐ x : ℝ ∂volume, f x = (1 + (x / (q : ℝ)) ^ 2)⁻¹) ∧
      ‖f‖ = (q : ℝ) * Real.pi := by sorry

end OMA.S_mo_374935_c2
