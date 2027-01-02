-- corrects: mo-141739
import Mathlib

/-!
# 引入极点来计算整函数的直线积分
https://mathoverflow.net/questions/141739

原题征求高斯积分之外的例子。这里给出一族实轴积分。余弦分子的
两个零点恰好消去分母在 ±i 的零点。将分子改为复指数后，上半平面
出现简单极点 i。用解析因子 G 标明其留数，再用对称化还原原积分。
-/
namespace OMA.S_mo_141739_c2

open Complex MeasureTheory Filter
open scoped Topology

theorem main : ∀ t : ℝ, 0 < t →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z : ℂ, (1 + z ^ 2) * f z = cos (t * z) - cosh t) ∧
      Integrable (fun x : ℝ => f x) ∧
      (let F : ℂ → ℂ := fun z => exp (t * z * I) / (1 + z ^ 2)
       ∃ G : ℂ → ℂ, AnalyticAt ℂ G I ∧ G I ≠ 0 ∧
         G I = exp (-(t : ℂ)) / (2 * I) ∧
         (∀ᶠ z in 𝓝[≠] I, (z - I) * F z = G z) ∧
         (∀ x : ℝ, f x = (F x + F (-x)) / 2 - cosh t / (1 + (x : ℂ) ^ 2)) ∧
         Integrable (fun x : ℝ => F x) ∧
         (∫ x : ℝ, F x) = 2 * (Real.pi : ℂ) * I * G I ∧
         (∫ x : ℝ, f x) = (∫ x : ℝ, F x) - (Real.pi : ℂ) * cosh t ∧
         (∫ x : ℝ, f x) = -(Real.pi : ℂ) * sinh t) := by sorry

end OMA.S_mo_141739_c2
