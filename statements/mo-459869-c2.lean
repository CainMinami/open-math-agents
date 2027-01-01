-- corrects: mo-459869
import Mathlib

open Set MeasureTheory ProbabilityTheory Metric

namespace OMA.S_mo_459869_c2

/-!
在顶点仿射张成空间内，以指定顶点为原点。每轮独立地在闭球 B 内均匀提议一个
位移 x，若存在下述凸组合则接受并返回 e x，否则重试。结论给出正接受概率
及接受后在位移坐标中的均匀分布。平移等距，故这里使用多面体的内在体积。
-/
theorem main :
    ∀ {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n)) (i₀ : Fin m),
    let A := affineSpan ℝ (range v)
    let p : A := ⟨v i₀, subset_affineSpan ℝ _ (mem_range_self i₀)⟩
    letI : Nonempty A := ⟨p⟩
    let e := AffineIsometryEquiv.vaddConst ℝ p
    let B := closedBall (0 : A.direction) (∑ i, dist (v i) (v i₀))
    let C := {x : A.direction | ∃ (s : Finset (Fin m)) (w : Fin m → ℝ),
      (∀ i ∈ s, 0 ≤ w i) ∧ s.sum w = 1 ∧ s.affineCombination ℝ v w = ↑(e x)}
    let P := {x : A.direction | ↑(e x) ∈ convexHull ℝ (range v)}
    let μ : Measure A.direction := volume
    let q := cond μ B
    IsProbabilityMeasure q ∧ MeasurableSet C ∧ 0 < q C ∧
      IsProbabilityMeasure (cond q C) ∧ cond q C = cond μ P := by sorry

end OMA.S_mo_459869_c2
