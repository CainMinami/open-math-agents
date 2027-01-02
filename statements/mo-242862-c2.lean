-- corrects: mo-242862
import Mathlib

open MeasureTheory
open scoped Real RealInnerProductSpace ContDiff

namespace OMA.S_mo_242862_c2

noncomputable section

abbrev Block (m : ℕ) := EuclideanSpace ℝ (Fin (2 * m))
abbrev Parameters (m : ℕ) := WithLp 2 (Block m × Block m)

/-- 图像 x ↦ (x, ‖x‖²) 的 Gram 矩阵为 I + 4xxᵀ，以下为其面积 Jacobian。 -/
def areaFactor {m : ℕ} (x : Block m) : ℝ :=
  Real.sqrt (1 + 4 * ‖x‖ ^ 2)

/-- 乘积图像 (x,y) ↦ (x, ‖x‖², y, ‖y‖²) 上局部化诱导面积测度的 Fourier 变换。
Gram 矩阵为分块对角矩阵，故面积元为两个面积 Jacobian 的乘积乘以参数空间体积元。 -/
def surfaceFT {m : ℕ} (a : Parameters m → ℝ) (u : Block m) (s : ℝ)
    (v : Block m) (t : ℝ) : ℂ :=
  ∫ z : Parameters m,
    ((a z * areaFactor z.fst * areaFactor z.snd : ℝ) : ℂ) *
    Complex.exp (-2 * π * Complex.I *
      ((⟪u, z.fst⟫ + s * ‖z.fst‖ ^ 2 + ⟪v, z.snd⟫ + t * ‖z.snd‖ ^ 2 : ℝ) : ℂ))

/-- https://mathoverflow.net/questions/242862
原题要求高余维子流形上与维数有关的衰减结果。这里给出余维二、维数 d = 4m 的一族结果。
两个 2m 维抛物面的乘积具有有限型 k = 2，因为两个高度函数的 Hessian 的任意非零
线性组合的秩至少为 2m。允许任意光滑紧支撑截断 a，无需假定 a 能分离变量。
第一项给出分块估计，第二项给出所有方向上一致的平方模衰减，指数为 d/2 = 2m，
严格优于 1/k。这里取各块范数之和作为频率范数，与欧氏范数等价。 -/
theorem main : ∀ (m : ℕ), 0 < m → ∀ a : Parameters m → ℝ,
    ContDiff ℝ ∞ a → HasCompactSupport a →
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Block m) (s : ℝ) (v : Block m) (t : ℝ),
      ‖surfaceFT a u s v t‖ ≤ C / ((1 + ‖u‖ + |s|) ^ m * (1 + ‖v‖ + |t|) ^ m) ∧
      ‖surfaceFT a u s v t‖ ^ 2 ≤ C ^ 2 / (1 + ‖u‖ + |s| + ‖v‖ + |t|) ^ (2 * m) := by
  sorry

end

end OMA.S_mo_242862_c2
