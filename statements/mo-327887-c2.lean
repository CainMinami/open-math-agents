-- corrects: mo-327887
import Mathlib

/-!
# 第一象限的 Neumann 热核
原题 https://mathoverflow.net/questions/327887 要求半空间以外的显式例子。
取平面第一象限，分别对两条坐标轴作镜像，共有四个高斯项。
用光滑延拓的偏导数表述两条边上的 Neumann 条件。
初值按有界连续函数测试，积分在开象限上，源点允许位于边界或顶点。
-/
namespace OMA.S_mo_327887_c2
open Real MeasureTheory Set Filter Topology

noncomputable def gaussian (t x y : ℝ) : ℝ :=
  exp (-(1 / (4 * t)) * (y - x) ^ 2) / (√π * (2 * √t))

noncomputable def reflected (t x y : ℝ) : ℝ :=
  gaussian t x y + gaussian t (-x) y

noncomputable def kernel (t a b u v : ℝ) : ℝ :=
  reflected t a u * reflected t b v

theorem main : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    (∀ t : ℝ, 0 < t →
      (∀ u v : ℝ, 0 < kernel t a b u v ∧
        DifferentiableAt ℝ (fun z => kernel t a b z v) u ∧
        DifferentiableAt ℝ (fun z => kernel t a b u z) v ∧
        DifferentiableAt ℝ (deriv fun z => kernel t a b z v) u ∧
        DifferentiableAt ℝ (deriv fun z => kernel t a b u z) v ∧
        HasDerivAt (fun s => kernel s a b u v)
          (deriv (deriv fun z => kernel t a b z v) u +
           deriv (deriv fun z => kernel t a b u z) v) t) ∧
      (∀ v : ℝ, HasDerivAt (fun z => kernel t a b z v) 0 0) ∧
      (∀ u : ℝ, HasDerivAt (fun z => kernel t a b u z) 0 0) ∧
      (∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), kernel t a b u v) = 1) ∧
    ∀ f : ℝ × ℝ → ℝ, Continuous f → (∃ C : ℝ, ∀ p, ‖f p‖ ≤ C) →
      Tendsto (fun t => ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
        kernel t a b u v * f (u, v)) (𝓝[>] 0) (𝓝 (f (a, b))) := by sorry

end OMA.S_mo_327887_c2
