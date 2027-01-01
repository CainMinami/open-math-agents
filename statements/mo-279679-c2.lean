-- corrects: mo-279679
import Mathlib

/-!
对非空交集估计高斯平均宽度。两个椭球可退化，参数空间维数可不同。
对每个方向 g，除了分别使用两个椭球的支撑函数，还可把 g 分成
g - q 和 q，其中 q = P g + z。三个上界在积分前取最小值。
-/
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace OMA.S_mo_279679_c2

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

def region {m k n : ℕ} (A : Vec m →L[ℝ] Vec n) (B : Vec k →L[ℝ] Vec n)
    (c : Vec n) : Set (Vec n) :=
  (A '' Metric.closedBall 0 1) ∩ ((fun v => B v + c) '' Metric.closedBall 0 1)

noncomputable def bound {m k n : ℕ} (A : Vec m →L[ℝ] Vec n)
    (B : Vec k →L[ℝ] Vec n) (c : Vec n) (P : Vec n →L[ℝ] Vec n) (z g : Vec n) : ℝ :=
  let q := P g + z
  min ‖ContinuousLinearMap.adjoint A g‖
    (min (‖ContinuousLinearMap.adjoint B g‖ + ⟪c, g⟫)
      (‖ContinuousLinearMap.adjoint A (g - q)‖ +
        (‖ContinuousLinearMap.adjoint B q‖ + ⟪c, q⟫)))

theorem main : ∀ {m k n : ℕ} (A : Vec m →L[ℝ] Vec n) (B : Vec k →L[ℝ] Vec n)
    (c : Vec n), (region A B c).Nonempty →
    ∀ (P : Vec n →L[ℝ] Vec n) (z : Vec n),
    (∫ g, sSup ((fun x => ⟪x, g⟫) '' region A B c) ∂stdGaussian (Vec n)) ≤
      ∫ g, bound A B c P z g ∂stdGaussian (Vec n) := by
  sorry

end OMA.S_mo_279679_c2
