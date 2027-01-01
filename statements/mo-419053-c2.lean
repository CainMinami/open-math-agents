-- corrects: mo-419053
import Mathlib

/-!
# 单位球面上的 L² 函数到负阶 Sobolev 空间的嵌入

https://mathoverflow.net/questions/419053

取任意正维数 d = n + 1。用坐标半球上的图像积分公式定义通常的球面面积测度。
在第 i 个坐标为 ±h(y) 的开半球上，h(y) = √(1 - ‖y‖²)，面积元为 dy / h(y)。
用单位分解 ∑ᵢ ωᵢ² = 1，将 ωᵢ² dσ 分给相应的正、负半球，得到 h(y) dy。
在赤道上这一项的权重为零，实平方根也使单位球外的密度自动为零。
因此下方的和给出完整的 dσ，无需在图像边界处除以零。
-/

namespace OMA.S_mo_419053_c2

open MeasureTheory
open scoped ENNReal

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Patch (n : ℕ) := Fin (n + 1) × Bool

/-- 把最后一个坐标移到第 i 个位置的正交坐标系。 -/
def frame {n : ℕ} (i : Fin (n + 1)) : WithLp 2 (E n × ℝ) ≃ₗᵢ[ℝ] E (n + 1) :=
  (((EuclideanSpace.basisFun (Fin n) ℝ).prod (OrthonormalBasis.singleton (Fin 1) ℝ)).reindex
    (finSumFinEquiv.trans (Equiv.swap (Fin.last n) i))).repr

def height {n : ℕ} (y : E n) : ℝ := Real.sqrt (1 - ‖y‖ ^ 2)

def graphPoint {n : ℕ} (a : Patch n) (y : E n) : E (n + 1) :=
  frame a.1 (WithLp.toLp 2 (y, if a.2 then height y else -height y))

/-- 第 i 个坐标的平方加权的半球面积测度。 -/
def patchMeasure {n : ℕ} (a : Patch n) : Measure (E (n + 1)) :=
  (volume.withDensity fun y : E n => ENNReal.ofReal (height y)).map (graphPoint a)

/-- 单位球面上的面积测度，作为环境空间上的测度。 -/
def surface (n : ℕ) : Measure (E (n + 1)) :=
  ∑ a : Patch n, patchMeasure a

/-- f dσ 的 Fourier 变换，采用指数 -2πi⟨ω,x⟩。 -/
def ext {n : ℕ} (f : E (n + 1) → ℂ) (x : E (n + 1)) : ℂ :=
  ∫ ω, Complex.exp (↑(-2 * Real.pi * inner ℝ ω x) * Complex.I) * f ω ∂surface n

theorem main : ∀ (n : ℕ) (s : ℝ), 1 / 2 < s → ∃ C : ℝ, 0 < C ∧
    ∀ f : E (n + 1) → ℂ, MemLp f 2 (surface n) →
      (∫⁻ x : E (n + 1), ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-s)) * ‖ext f x‖ₑ ^ 2)
        ≤ ENNReal.ofReal C * ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂surface n := by
  sorry

end

end OMA.S_mo_419053_c2
