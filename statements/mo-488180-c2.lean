-- corrects: mo-488180
import Mathlib

/-!
# 共用近似特征向量与特征值逼近

原题 https://mathoverflow.net/questions/488180

对每个标量 z，刻画哪些有界紧算子序列能对所有固定的非零向量保证原题结论。
零向量对任意 z 的残差恒为零，故按特征向量的通常约定排除。
判据只使用算子序列的预解集、零点处的单射性和伴随算子图的弱星聚点。
在无穷维空间，零可以属于紧算子的谱而不是特征值，故须单独处理。

还证明一个无需检查预解集的充分条件。若从某项起每个算子都满足一个在原标量域
上完全分裂的首一多项式，且次数有统一上界，则对每个 z 都满足判据。

另给出一对实平面上的序列。两者都不逐点收敛，同一向量的残差范数逐项
相等且严格为正并趋于零，但一个序列从无实特征值，另一个满足逼近结论。
-/

namespace OMA.S_mo_488180_c2

open Filter Topology

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

def Approximated (A : ℕ → X →L[𝕜] X) (z : 𝕜) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∃ w : 𝕜, Module.End.HasEigenvalue (A n).toLinearMap w ∧ ‖w - z‖ < ε

/-- 允许对偶单位球中的泛函随 n 变化。聚点按拓扑定义，不要求有收敛子列。 -/
def AdjointLimits (A : ℕ → X →L[𝕜] X) : Set (WeakDual 𝕜 X × WeakDual 𝕜 X) :=
  {p | ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧
    MapClusterPt p atTop (fun n => ((f n).toWeakDual, StrongDual.toWeakDual ((f n).comp (A n))))}

/-- 在指定开球内，非零点全在预解集中，若球含零还要求算子单射。 -/
def Gap (T : X →L[𝕜] X) (z : 𝕜) (r : ℝ) : Prop :=
  ∀ w : 𝕜, ‖w - z‖ < r →
    (w = 0 → Function.Injective T) ∧ (w ≠ 0 → w ∈ resolventSet 𝕜 T)

/-- 每当某个固定半径的空隙无穷多次出现，聚点给出的 g - z f 必须分离点。 -/
def DualCriterion (A : ℕ → X →L[𝕜] X) (z : 𝕜) : Prop :=
  ∀ r : ℝ, 0 < r → (∃ᶠ n in atTop, Gap (A n) z r) →
    ∀ x : X, x ≠ 0 → ∃ p ∈ AdjointLimits A, p.2 x ≠ z * p.1 x

/-- 将线性因子之积作用于向量。空积为恒等映射。 -/
def applyFactors (T : X →L[𝕜] X) : List 𝕜 → X → X
  | [], x => x
  | a :: l, x => T (applyFactors T l x) - a • applyFactors T l x

def UniformlySplit (A : ℕ → X →L[𝕜] X) : Prop :=
  ∃ D : ℕ, ∀ᶠ n in atTop, ∃ l : List 𝕜, l.length ≤ D ∧ ∀ y, applyFactors (A n) l y = 0

theorem main :
    (∀ (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      (A : ℕ → X →L[𝕜] X) (z : 𝕜),
      (∀ n, IsCompactOperator (A n)) → (∃ M : ℝ, ∀ n, ‖A n‖ ≤ M) →
      (((∀ x : X, x ≠ 0 →
        Tendsto (fun n => ‖A n x - z • x‖) atTop (𝓝 0) → Approximated A z) ↔
        DualCriterion A z) ∧ (UniformlySplit A → DualCriterion A z))) ∧
    (∃ (A B : ℕ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (x : ℝ × ℝ), x ≠ 0 ∧
      (∀ T ∈ ({A, B} : Set (ℕ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))),
        (∀ n, IsCompactOperator (T n)) ∧ (∃ M : ℝ, ∀ n, ‖T n‖ ≤ M) ∧
        (∃ y, ¬ ∃ v, Tendsto (fun n => T n y) atTop (𝓝 v)) ∧
        (∀ n, 0 < ‖T n x - x‖) ∧ Tendsto (fun n => ‖T n x - x‖) atTop (𝓝 0)) ∧
      (∀ n, ‖A n x - x‖ = ‖B n x - x‖) ∧
      (∀ n w, ¬ Module.End.HasEigenvalue (A n).toLinearMap w) ∧ Approximated B 1) := by sorry

end OMA.S_mo_488180_c2
