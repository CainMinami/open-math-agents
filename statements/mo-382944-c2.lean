-- corrects: mo-382944
import Mathlib

namespace OMA.S_mo_382944_c2

open MeasureTheory NormedSpace

/-!
https://mathoverflow.net/questions/382944

重初始化对法向量计算的作用。结论适用于任意观察区域，因而也适用于有界
Lipschitz 域。界面外几乎处处，带符号距离满足 eikonal 方程，因而满足
重初始化方程的稳态条件。此时梯度的绝对误差对单位法向量的影响至多放大
两倍。反之，同一界面的正比例表示可以让任意小的绝对误差翻转法向量。
这里研究稳态的性质，不断言演化收敛或经典解唯一。
-/
theorem main :
    ∀ (n : ℕ) (Ω A : Set (EuclideanSpace ℝ (Fin n)))
      (f : EuclideanSpace ℝ (Fin n) → ℝ),
      A ⊆ Ω → (frontier A).Nonempty →
      (∀ x ∈ Ω, (0 < f x ↔ x ∈ interior A) ∧ (f x = 0 ↔ x ∈ frontier A)) →
      let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
        @ite ℝ (x ∈ A) (Classical.propDecidable _) (Metric.infDist x (frontier A))
          (-Metric.infDist x (frontier A))
      (∀ x ∈ Ω, Real.sign (φ x) = Real.sign (f x) ∧
        |φ x| = Metric.infDist x (frontier A)) ∧
      {x ∈ Ω | φ x = 0} = Ω ∩ frontier A ∧
      (∀ᵐ x ∂volume, x ∈ Ω → x ∉ frontier A →
        DifferentiableAt ℝ φ x ∧ ‖gradient φ x‖ = 1 ∧
        Real.sign (φ x) * (‖gradient φ x‖ - 1) = 0 ∧
        (∀ v, ‖NormedSpace.normalize v - gradient φ x‖ ≤ 2 * ‖v - gradient φ x‖) ∧
        (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
          (∀ y, Real.sign (c * φ y) = Real.sign (φ y)) ∧
          ∃ v, ‖v - gradient (fun y => c * φ y) x‖ < ε ∧
            NormedSpace.normalize v = -gradient φ x)) := by sorry

end OMA.S_mo_382944_c2
