-- corrects: mo-199848
import Mathlib

/-!
MathOverflow 199848. 在整个有界开区域上考察统一的短时间经典适定性，
不附加侧边界数据。有限维实内积空间涵盖任意维欧氏空间。
经典解要求函数和两个一阶偏导连续，初始时刻取右时间导数。
唯一性只比较柱体内的值。这里不讨论单个内点附近的解芽。
-/
namespace OMA.S_mo_199848_c2

open Set

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ClassicalSolution (D : Set E) (g : E → ℝ) (σ u : E → ℝ → ℝ) (T : ℝ) : Prop :=
  (∀ x ∈ D, u x 0 = g x) ∧
  ContinuousOn (Function.uncurry u) (D ×ˢ Ico 0 T) ∧
  ContinuousOn (fun z : E × ℝ => fderiv ℝ (fun y => u y z.2) z.1) (D ×ˢ Ico 0 T) ∧
  ContinuousOn (fun z : E × ℝ => derivWithin (u z.1) (Ici 0) z.2) (D ×ˢ Ico 0 T) ∧
  ∀ x ∈ D, ∀ t ∈ Ico 0 T,
    DifferentiableAt ℝ (fun y => u y t) x ∧
    HasDerivWithinAt (u x)
      (σ x t * Real.sqrt (1 + ‖fderiv ℝ (fun y => u y t) x‖ ^ 2)) (Ici 0) t

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (D : Set E), IsOpen D → IsConnected D → Bornology.IsBounded D →
    ∀ (ε : ℝ), 0 < ε → ∀ (g : E → ℝ) (σ : E → ℝ → ℝ),
    AnalyticOnNhd ℝ g D →
    (∀ t ∈ Icc 0 ε, AnalyticOnNhd ℝ (fun x => σ x t) D) →
    (∀ x ∈ D, ∃ K, LipschitzOnWith K (σ x) (Icc 0 ε)) →
    ContinuousOn (Function.uncurry σ) (D ×ˢ Icc 0 ε) →
    ∃ T ∈ Ioc 0 ε, ∃ u, ClassicalSolution D g σ u T ∧
      ∀ v, ClassicalSolution D g σ v T → ∀ x ∈ D, ∀ t ∈ Ico 0 T, v x t = u x t := by sorry

end OMA.S_mo_199848_c2
