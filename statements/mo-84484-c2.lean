-- corrects: mo-84484
import Mathlib

namespace OMA.S_mo_84484_c2
open MeasureTheory Metric
open scoped BigOperators

/-!
二维分块重心求积。计数模型为固定区域预处理后对 f 的点值查询次数。
每块只需面积和一阶矩。允许曲边和非凸区域，要求 f 在包围区域内有光滑延拓，
因为非凸块的重心可能在区域之外。使用乘积空间的最大范数。
-/
abbrev Plane := ℝ × ℝ

def Mesh (S : Set Plane) (N : ℕ) (h : ℝ) (T : Fin N → Set Plane) : Prop :=
  (∀ i, MeasurableSet (T i)) ∧
  (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
  (⋃ i, T i) = S ∧
  ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, ‖x - y‖ ≤ h

noncomputable def center (U : Set Plane) : Plane :=
  (volume.real U)⁻¹ • ∫ x in U, x

noncomputable def rule {N : ℕ} (T : Fin N → Set Plane) (f : Plane → ℝ) : ℝ :=
  ∑ i, volume.real (T i) * f (center (T i))

def SmoothBound (a : Plane) (R M : ℝ) (f : Plane → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∀ x ∈ closedBall a R, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M

/-!
任意给定网格的误差至多为 M h² |S|。对满足 N h² ≤ K |S| 的三角剖分，
取 N ≥ K |S|² M / ε 即可。第二部分直接构造统一网格，无需假设剖分存在。
-/
theorem main : ∀ (S : Set Plane) (a : Plane) (R M : ℝ),
    MeasurableSet S → S ⊆ ball a R → 0 < R → 0 ≤ M →
    (∀ (N : ℕ) (h : ℝ) (T : Fin N → Set Plane), Mesh S N h T →
      ∀ f, SmoothBound a R M f →
        |(∫ x in S, f x) - rule T f| ≤ M * h ^ 2 * volume.real S) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (T : Fin N → Set Plane),
      (N : ℝ) ≤ 2 + 8 * R ^ 2 * M * volume.real S / ε ∧
      (∀ f, SmoothBound a R M f → |(∫ x in S, f x) - rule T f| ≤ ε)) := by
  sorry
end OMA.S_mo_84484_c2
