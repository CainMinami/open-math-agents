-- corrects: mo-513908
import Mathlib

/-!
https://mathoverflow.net/questions/513908

谱测度的几何解释。给定有界自伴算子的谱表示，谱带取代有限维的特征方向。
可数分割给出正交分解，半径 r 的谱带上算子与中心标量的误差至多为 r，
单点谱投影的像恰为对应特征空间。这里用谱积分的范数公式描述算子与谱测度
的联系。问题关注已有谱表示的意义，故不要求重新构造谱测度。
-/

namespace OMA.S_mo_513908_c2

open MeasureTheory Function
open scoped InnerProductSpace

structure SpectralResolution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) where
  P : Set ℝ → H →L[ℂ] H
  total : ∀ x, P Set.univ x = x
  symm : ∀ s, MeasurableSet s → ∀ x y, ⟪P s x, y⟫_ℂ = ⟪x, P s y⟫_ℂ
  mul : ∀ s t, MeasurableSet s → MeasurableSet t → ∀ x, P s (P t x) = P (s ∩ t) x
  add : ∀ s : ℕ → Set ℝ, (∀ i, MeasurableSet (s i)) → Pairwise (Disjoint on s) →
    ∀ x, HasSum (fun i => P (s i) x) (P (⋃ i, s i) x)
  μ : H → Measure ℝ
  mass : ∀ x s, MeasurableSet s → μ x s = ENNReal.ofReal (‖P s x‖ ^ 2)
  moment : ∀ x (a : ℝ), Integrable (fun t : ℝ => (t - a)^2) (μ x) ∧
    ‖T x - a • x‖ ^ 2 = ∫ t, (t - a)^2 ∂μ x

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (_hinf : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H), IsSelfAdjoint T →
    ∀ E : SpectralResolution T,
    (∀ s : ℕ → Set ℝ, (∀ i, MeasurableSet (s i)) → Pairwise (Disjoint on s) →
      (⋃ i, s i) = Set.univ → (∀ x, HasSum (fun i => E.P (s i) x) x) ∧
      ∀ i j, i ≠ j → ∀ x y, ⟪E.P (s i) x, E.P (s j) y⟫_ℂ = 0) ∧
    (∀ (a r : ℝ), 0 ≤ r → ∀ s : Set ℝ, MeasurableSet s →
      (∀ t ∈ s, |t - a| ≤ r) → ∀ x, ‖T (E.P s x) - a • E.P s x‖ ≤ r * ‖E.P s x‖) ∧
    ∀ (a : ℝ) (x : H), T x = a • x ↔ E.P {a} x = x := by sorry

end OMA.S_mo_513908_c2
