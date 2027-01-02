-- corrects: mo-334521
import Mathlib

/-!
# 光滑实相位振荡积分的 L¹ 估计

原题 https://mathoverflow.net/questions/334521

对任意维数、任意光滑实相位（包括 y ↦ √(1 + ‖y‖²)）和光滑紧支撑振幅，
非零振幅时 L¹ 范数有与 λ 无关的正下界，因而没有衰减。上界为
O((1 + |λ|)^(n/2))。最后一个不等式把任意一致逐点上界 M 转为 L¹ 下界，
特别是若已有 n/2 阶逐点衰减估计，就得到同阶的 L¹ 增长下界。
-/

open MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

namespace OMA.S_mo_334521_c2

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def osc {n : ℕ} (f : Space n → ℂ) (φ : Space n → ℝ)
    (l : ℝ) (x : Space n) : ℂ :=
  ∫ y, Complex.exp (((⟪y, x⟫ + l * φ y : ℝ) : ℂ) * Complex.I) * f y

theorem main : ∀ (n : ℕ) (f : Space n → ℂ) (φ : Space n → ℝ),
    ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ ∞ φ →
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℝ,
      Integrable (osc f φ l) ∧
      (∀ y, (2 * π) ^ n * ‖f y‖ ≤ ∫ x, ‖osc f φ l x‖) ∧
      (∫ x, ‖osc f φ l x‖) ≤ C * √((1 + |l|) ^ n) ∧
      (∀ M : ℝ, (∀ x, ‖osc f φ l x‖ ≤ M) →
        (2 * π) ^ n * (∫ y, ‖f y‖ ^ 2) ≤ M * ∫ x, ‖osc f φ l x‖) := by
  sorry

end OMA.S_mo_334521_c2
