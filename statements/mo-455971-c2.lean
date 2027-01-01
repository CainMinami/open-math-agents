-- corrects: mo-455971
import Mathlib

/-!
# 亏格三的三重周期极小曲面的 Gauss 曲率比

原题 https://mathoverflow.net/questions/455971 要求一个与曲面无关且严格大于 1 的下界。

采用标准的 Weierstrass 坐标表述，见 Hao Chen, *The Primitive and Diamond
surfaces locally minimize the variance of Gauss curvature*, arXiv:2608.02120,
§§1.1–1.4，特别是 (1)、(4)、(6)、(7) 及 Remark 2。

对嵌入体积为 1 的平坦三维环面的 balanced 亏格三极小曲面，Gauss 映射是
球面的二重分支覆盖，八个不同的分支值为 p。两张叶上 K 相同，-K 是正的
尺度因子 c 乘上八个弦长之半的乘积。每张叶的面积元为 dσ/(-K)，σ 为
单位球面的标准面积。下文直接在这些坐标中定义 K 和两张叶合计的面积密度。
分支值处的密度取值不影响积分。

这里将下界加强到所有八点 Weierstrass 数据和所有正尺度。这样自动涵盖
周期闭合、嵌入、平衡和晶格体积归一化所选出的子族，无需假定每组数据
都能给出闭合曲面。几何坐标表示取自上述文献，命题不涉及该表示的分类证明。
-/

namespace OMA.S_mo_455971_c2

open MeasureTheory
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev TwoSphere := Metric.sphere (0 : Space) 1
abbrev σ : Measure TwoSphere := (volume : Measure Space).toSphere

def profile (p : Fin 8 → TwoSphere) (x : TwoSphere) : ℝ :=
  ∏ i, dist x (p i) / 2

def gaussK (p : Fin 8 → TwoSphere) (c : ℝ) (x : TwoSphere) : ℝ :=
  -c * profile p x

def areaDensity (p : Fin 8 → TwoSphere) (c : ℝ) (x : TwoSphere) : ℝ :=
  2 / (-gaussK p c x)

theorem main : ∃ ε : ℝ, 0 < ε ∧
    ∀ (p : Fin 8 → TwoSphere), Function.Injective p → ∀ c : ℝ, 0 < c →
      let K := gaussK p c
      let a := areaDensity p c
      Integrable a σ ∧
      (∫ x, K x * a x ∂σ) = -8 * Real.pi ∧
      1 + ε ≤ ((∫ x, K x ^ 2 * a x ∂σ) * (∫ x, a x ∂σ)) /
        (∫ x, K x * a x ∂σ) ^ 2 := by sorry

end
end OMA.S_mo_455971_c2
