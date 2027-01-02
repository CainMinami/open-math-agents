-- corrects: mo-298284
import Mathlib

/-!
MathOverflow 298284, https://mathoverflow.net/questions/298284

原式的反例。取闭曲面 T = (ℝ/ℤ)²，度量为 ρ (dx² + dy²)，其中 ρ = 4πc。
在两种尺度 c = 1, 2 中，至少一种违反题中的恒等式。
以下用平移坐标写出微分算子，谱由完整的 L² 特征基给出，去掉零模并保留重数。
-/

namespace OMA.S_mo_298284_c2

noncomputable section
open MeasureTheory UnitAddTorus

abbrev Torus := UnitAddTorus (Fin 2)
abbrev Mode := Fin 2 → ℤ

/-- 单位基本域上的归一化 Haar 测度 dx dy。 -/
def dxdy : Measure Torus := Measure.pi fun _ => AddCircle.haarAddCircle

def density (c : ℝ) (_ : Torus) : ℝ := 4 * Real.pi * c

/-- 沿两个坐标方向求二阶导数之和。 -/
def traceHessian {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus → E) (p : Torus) : E :=
  deriv (deriv fun t : ℝ => f (p + ![(t : UnitAddCircle), 0])) 0 +
  deriv (deriv fun t : ℝ => f (p + ![0, (t : UnitAddCircle)])) 0

/-- 二维共形坐标中的非负号约定 Laplace–Beltrami 算子。 -/
def laplaceBeltrami (c : ℝ) (f : Torus → ℂ) (p : Torus) : ℂ :=
  -traceHessian f p / (density c p : ℂ)

/-- 共形度量的高斯曲率 K = −(∂ₓ² + ∂ᵧ²) log ρ / (2ρ)。 -/
def gaussianCurvature (c : ℝ) (p : Torus) : ℝ :=
  -traceHessian (fun q => Real.log (density c q)) p / (2 * density c p)

/-- dA = ρ dx dy。 -/
def totalCurvature (c : ℝ) : ℝ :=
  ∫ p, gaussianCurvature c p * density c p ∂dxdy

/-- Minakshisundaram–Pleijel 谱 ζ 函数。度量的面积元与 dx dy 仅相差正常数，
故可用 dx dy 归一化特征基。每个 Fourier 模式贡献一项，唯一的常数模除外。 -/
def IsSpectralZeta (c : ℝ) (Z : ℂ → ℂ) : Prop :=
  (∃ (B : HilbertBasis Mode ℂ (Lp ℂ 2 dxdy)) (ev : Mode → ℝ),
    (∀ n, ⇑(B n) =ᵐ[dxdy] ⇑(mFourier n)) ∧
    (∀ n p, laplaceBeltrami c (mFourier n) p = (ev n : ℂ) * mFourier n p) ∧
    ev 0 = 0 ∧ (∀ n, n ≠ 0 → 0 < ev n) ∧
    ∀ s : ℂ, 1 < s.re →
      HasSum (fun n => if n = 0 then 0 else 1 / (ev n : ℂ) ^ s) (Z s)) ∧
  Meromorphic Z ∧ (∀ s, s ≠ 1 → DifferentiableAt ℂ Z s)

/-- 存在闭黎曼曲面，其谱 ζ 函数在零点的导数不等于总高斯曲率的十二分之一。 -/
theorem main :
    ∃ c : ℝ, (c = 1 ∨ c = 2) ∧ 0 < c ∧
      ∃ Z : ℂ → ℂ, IsSpectralZeta c Z ∧
        deriv Z 0 ≠ (1 / 12 : ℂ) * (totalCurvature c : ℂ) := by
  sorry

end
end OMA.S_mo_298284_c2
