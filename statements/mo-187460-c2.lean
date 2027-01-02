-- corrects: mo-187460
import Mathlib

/-!
# 无界域上迹不等式的最佳常数

原题 https://mathoverflow.net/questions/187460

原题的几何条件不足以保证存在有限常数。这里固定一个三维喇叭形域，
其正方形截面的边长为 w(x)。采用直角坐标 ((x,y),z) 和乘积 Lebesgue 测度，
用三个偏导数的平方和表示欧氏梯度的模平方。

用四个面的参数化定义边界面积测度，纵向参数为 x，横向参数满足 0 < t < 1。
两个平面的面积元为 w dx dt。另外两个面上，两个切向量的叉积的模为
w √(1 + (w')²)，棱线的面积为零。

反例函数在全空间上为 C¹，限制到域内后函数及梯度均平方可积，因此属于 H¹。
其迹就是在边界上的限制。对每个有限常数都能在这类函数中找到反例。
-/

namespace OMA.S_mo_187460_c2

open MeasureTheory Set
open scoped ENNReal

abbrev Point := (ℝ × ℝ) × ℝ

noncomputable def w (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹

def horn : Set Point :=
  {p | p.1.2 ∈ Ioo 0 (w p.1.1) ∧ p.2 ∈ Ioo 0 (w p.1.1)}

noncomputable def areaFactor (x : ℝ) : ℝ :=
  w x * Real.sqrt (1 + (deriv w x) ^ 2)

noncomputable def face (d : ℝ → ℝ) (F : ℝ × ℝ → Point) : Measure Point :=
  ((volume.withDensity (fun x => ENNReal.ofReal (d x))).prod
    (volume.restrict (Ioo (0 : ℝ) 1))).map F

noncomputable def surface : Measure Point :=
  (face w (fun (x,t) => ((x, w x * t), 0)) +
   face w (fun (x,t) => ((x, 0), w x * t))) +
  (face areaFactor (fun (x,t) => ((x, w x * t), w x)) +
   face areaFactor (fun (x,t) => ((x, w x), w x * t)))

noncomputable def gradSq (u : Point → ℝ) (p : Point) : ℝ :=
  (fderiv ℝ u p ((1,0),0)) ^ 2 +
  (fderiv ℝ u p ((0,1),0)) ^ 2 +
  (fderiv ℝ u p ((0,0),1)) ^ 2

theorem main :
    IsOpen horn ∧ IsSimplyConnected horn ∧ ¬ Bornology.IsBounded horn ∧
    0 < volume horn ∧ volume horn < ∞ ∧
    0 < surface (frontier horn) ∧ surface (frontier horn) < ∞ ∧
    ∀ C : ℝ, ∃ u : Point → ℝ,
      ContDiff ℝ 1 u ∧
      IntegrableOn (fun p => u p ^ 2) horn ∧ IntegrableOn (gradSq u) horn ∧
      IntegrableOn u (frontier horn) surface ∧
      IntegrableOn (fun p => u p ^ 2) (frontier horn) surface ∧
      (∫ p in frontier horn, u p ∂surface) = 0 ∧
      C * (∫ p in horn, gradSq u p) < ∫ p in frontier horn, u p ^ 2 ∂surface := by sorry

end OMA.S_mo_187460_c2
