-- corrects: mo-406684
import Mathlib

/-!
MathOverflow 406684  https://mathoverflow.net/questions/406684

将 rising sun 引理推广到任意方向的平行直线族。在每条直线上减去斜率为 q 的
线性函数，从右侧照射。若图像从 a 到 b 下降，则每个介于两端高度之间的水平
都在受光部分达到。因此下降量至多为 Lipschitz 常数乘以受光部分的长度。
将 v 取反即从另一侧照射。

第二个结论使用上述估计。在持续阴影集的密度点考察正负函数的有理斜率，
先证明沿线几乎处处可微，再由测度分解、Morrey 的线性性论证和可数稠密方向
得到任意维欧氏空间上的 Rademacher 定理。
-/

namespace OMA.S_mo_406684_c2

open MeasureTheory Set
open scoped NNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def shadow (g : ℝ → ℝ) (b : ℝ) : Set ℝ :=
  {x | ∃ y ∈ Ioc x b, g x < g y}

def DirectionalSun (n : ℕ) : Prop :=
  ∀ (C : ℝ≥0) (f : Space n → ℝ), LipschitzWith C f →
    ∀ (p v : Space n) (q a b : ℝ), a ≤ b →
      let g := fun t : ℝ => f (p + t • v) - q * t
      let lit := Ico a b \ shadow g b
      Ioo (g b) (g a) ⊆ g '' lit ∧
        g a - g b ≤ (C * ‖v‖ + |q|) * volume.real lit

theorem main : ∀ n : ℕ, DirectionalSun n ∧
    ∀ (C : ℝ≥0) (f : Space n → ℝ), LipschitzWith C f →
      ∀ᵐ x ∂(volume : Measure (Space n)), DifferentiableAt ℝ f x := by sorry

end OMA.S_mo_406684_c2
