-- corrects: mo-173052
import Mathlib

/-!
MathOverflow 173052. 联合最大似然（classification likelihood）把隐变量
赋值也作为优化变量。hard EM 是交替优化这一目标的一种方法，未必达到全局最优。

按 Vincent Lous 的回答，每个观测配一个隐变量。X 表示整批观测的取值空间，
无需独立性。对有限参数集计算候选对数，这只描述搜索空间大小。
对任意参数集，联合最优等价于最大化边际似然乘以后验赋值概率。
零似然处按实数除法约定将权重置零。联合最优参数的边际似然至少为
任意竞争者的 1/K，其中 K 是隐变量赋值数。最后证明该界尖锐，
即使要求联合解唯一，仍可实现 1/K 与 1 之间的每个比值。
-/

namespace OMA.S_mo_173052_c2

theorem main : ∀ (Z : Type) [Fintype Z] [Nonempty Z] (n : ℕ),
    (∀ (Θ : Type) [Fintype Θ],
      Fintype.card (Θ × (Fin n → Z)) = Fintype.card Θ * Fintype.card Z ^ n) ∧
    (∀ (Θ X : Type) [Fintype X] (p : Θ → X → (Fin n → Z) → ℝ),
      (∀ t x z, 0 ≤ p t x z) → (∀ t, ∑ x, ∑ z, p t x z = 1) →
      ∀ (x : X) (a : Θ) (w : Fin n → Z),
        let L := fun t => ∑ z, p t x z
        let post := fun t z => p t x z / L t
        ((∀ t z, p t x z ≤ p a x w) ↔
          (∀ t z, L t * post t z ≤ L a * post a w)) ∧
        ((∀ t z, p t x z ≤ p a x w) →
          ∀ t, L t ≤ (Fintype.card Z : ℝ) ^ n * L a)) ∧
    (∀ r : ℝ, 1 / (Fintype.card Z : ℝ) ^ n < r → r < 1 →
      ∃ p : Bool → Bool → (Fin n → Z) → ℝ, ∃ w : Fin n → Z,
        (∀ t x z, 0 ≤ p t x z) ∧ (∀ t, ∑ x, ∑ z, p t x z = 1) ∧
        (∀ t z, (t, z) ≠ (true, w) → p t true z < p true true w) ∧
        (∑ z, p false true z) = 1 ∧ (∑ z, p true true z) = r) := by sorry

end OMA.S_mo_173052_c2
