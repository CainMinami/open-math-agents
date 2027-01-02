-- corrects: mo-200752
import Mathlib

/-!
# 偏迹的几何解释
https://mathoverflow.net/questions/200752

把 f 的输出在 Y 上与 y 配对，所得 U 上的自同态的迹就是偏迹与 y
的配对。对实单位球内的均匀概率测度，系数为 n + 2。原回答中的 n
对应单位球面上的均匀平均。
-/

namespace OMA.S_mo_200752_c2

open TensorProduct MeasureTheory Metric
open scoped TensorProduct RealInnerProductSpace

/-- 任意基下的分块偏迹，其配对等于沿同一个随机方向输入和测试的球内平均乘以 n + 2。 -/
theorem main : ∀ (X Y U : Type)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [MeasurableSpace U] [BorelSpace U]
    (f : X ⊗[ℝ] U →ₗ[ℝ] Y ⊗[ℝ] U)
    (ι : Type) [Fintype ι] (b : Module.Basis ι ℝ U) (x : X) (y : Y),
    ⟪∑ i, (TensorProduct.rid ℝ Y)
      (TensorProduct.map LinearMap.id (b.coord i) (f (x ⊗ₜ[ℝ] b i))), y⟫ =
    ((Module.finrank ℝ U : ℝ) + 2) *
      ⨍ z in ball (0 : U) 1, ⟪f (x ⊗ₜ[ℝ] z), y ⊗ₜ[ℝ] z⟫ := by sorry

end OMA.S_mo_200752_c2
