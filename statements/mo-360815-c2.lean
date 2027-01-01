-- corrects: mo-360815
import Mathlib

/-!
https://mathoverflow.net/questions/360815

原帖征询距离等值线的几何性质和文献。这里给出一个一般的凸曲线定理。
只在非负正交象限上要求连续、凸和单调。对角线上有值高于给定水平，
且平面上有点低于该水平时，同一个平面同胚把严格次水平集、次水平集
和等值线分别送到开圆盘、闭圆盘和圆周。第二部分明确包含距离和的情形。
-/

namespace OMA.S_mo_360815_c2

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def radii {n : ℕ} (P : Fin n → Plane) (x : Plane) : Fin n → ℝ :=
  fun i => dist x (P i)

def Oval (g : Plane → ℝ) (c : ℝ) : Prop :=
  Convex ℝ {x | g x ≤ c} ∧
  frontier {x | g x ≤ c} = {x | g x = c} ∧
  ∃ h : Plane ≃ₜ Plane, h '' {x | g x < c} = Metric.ball 0 1 ∧
    h '' {x | g x ≤ c} = Metric.closedBall 0 1 ∧
    h '' {x | g x = c} = Metric.sphere 0 1

theorem main : ∀ (n : ℕ) [NeZero n] (P : Fin n → Plane) (c : ℝ),
    (∀ f : (Fin n → ℝ) → ℝ, ContinuousOn f (Set.Ici 0) →
      ConvexOn ℝ (Set.Ici 0) f → MonotoneOn f (Set.Ici 0) →
      (∃ r : ℝ, 0 ≤ r ∧ c < f (fun _ => r)) →
      (∃ x, f (radii P x) < c) → Oval (fun x => f (radii P x)) c) ∧
    ((∃ x, (∑ i, dist x (P i)) < c) → Oval (fun x => ∑ i, dist x (P i)) c) := by sorry

end OMA.S_mo_360815_c2
