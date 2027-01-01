-- corrects: mo-463695
import Mathlib

/-!
MathOverflow 463695. 将有限正测度写成带非负权重的有限点列，允许重复点。
以所有实值函数为测试函数。判据是二次能量在零测度处连续。
使用任意滤子表达收敛，因为只检验序列无法检测不可数集上的障碍。
-/

namespace OMA.S_mo_463695_c2

open Filter Topology

theorem main : ∀ (X : Type) (d : X → X → ℝ),
    (∀ x, d x x = 0) → (∀ x y, d x y = d y x) → (∀ x y, 0 ≤ d x y) →
    ((∃ m : MetricSpace X, ∀ x y, d x y ≤ m.dist x y) ↔
      ∀ (I : Type) (l : Filter I) (n : I → ℕ)
        (p : ∀ i, Fin (n i) → X) (w : ∀ i, Fin (n i) → ℝ),
        (∀ i a, 0 ≤ w i a) →
        (∀ f : X → ℝ, Tendsto (fun i => ∑ a, w i a * f (p i a)) l (𝓝 0)) →
        Tendsto (fun i => ∑ a, ∑ b, w i a * w i b * d (p i a) (p i b)) l (𝓝 0)) := by sorry

end OMA.S_mo_463695_c2
