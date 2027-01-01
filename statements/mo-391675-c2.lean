-- corrects: mo-391675
import Mathlib

namespace OMA.S_mo_391675_c2

open MeasureTheory Set Metric

/-! 原题 https://mathoverflow.net/questions/391675
以线性单射 J 实现函数空间。有限有符号 Radon 测度写成两个有限内正则
Borel 测度之差，要求每个函数对两者均可积。 -/

def Represents {X B : Type} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (J : B →ₗ[ℝ] (X → ℝ)) (g : B → ℝ) : Prop :=
  ∃ μ ν : Measure X, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
    μ.InnerRegular ∧ ν.InnerRegular ∧ ∀ f : B,
      Integrable (J f) μ ∧ Integrable (J f) ν ∧
      g f = (∫ x, J f x ∂μ) - ∫ x, J f x ∂ν

def dualBall (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] : Set (WeakDual ℝ B) :=
  WeakDual.toStrongDual ⁻¹' closedBall 0 1

/-- 充分条件为单位球在 B 内对逐点收敛闭。无需预设点值泛函连续。 -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X], (∀ μ : Measure X, IsFiniteMeasure μ → μ.InnerRegular) →
    ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (J : B →ₗ[ℝ] (X → ℝ)), Function.Injective J →
    (∀ f : B, J f ∈ closure (J '' closedBall 0 1) → ‖f‖ ≤ 1) →
    let M := {g : WeakDual ℝ B | Represents J g}
    Dense M ∧ closure (M ∩ dualBall B) = dualBall B ∧
      ∀ f : B, IsLUB ((fun g : WeakDual ℝ B => g f) '' (M ∩ dualBall B)) ‖f‖ := by sorry

end OMA.S_mo_391675_c2
