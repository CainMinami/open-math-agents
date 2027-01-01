-- corrects: mo-320497
import Mathlib

/-!
# 有限群直幂上的球体积中心极限定理

https://mathoverflow.net/questions/320497

任取非平凡有限群及其左不变度量。在直幂上取各坐标距离之和。
以均匀随机群元素到单位元的距离计算单坐标均值与方差。
球心可以随维数任意改变。极限高斯分布保留单坐标方差。
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace OMA.S_mo_320497_c2

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G] [MetricSpace G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (_hinv : ∀ a x y : G, dist (a * x) (a * y) = dist x y),
    let U := (PMF.uniformOfFintype G).toMeasure
    let m := ∫ x, dist (1 : G) x ∂U
    let v := variance (fun x : G => dist 1 x) U
    0 < v ∧ ∀ (c : (n : ℕ) → Fin n → G) (t : ℝ),
      Tendsto (fun n : ℕ =>
        (Nat.card {y : Fin n → G //
          ∑ i, dist (c n i) (y i) ≤ (n : ℝ) * m + Real.sqrt n * t} : ℝ) /
          (Fintype.card G : ℝ) ^ n)
        atTop (𝓝 ((gaussianReal 0 v.toNNReal).real (Set.Iic t))) := by
  sorry

end OMA.S_mo_320497_c2
