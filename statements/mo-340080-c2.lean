-- corrects: mo-340080
import Mathlib

namespace OMA.S_mo_340080_c2

open Filter Topology MeasureTheory

noncomputable def kernel (F : ℂ → ℂ) (x : ℝ) : ℂ :=
  Complex.I * (F (x * Complex.I) - F (-((x : ℂ) * Complex.I))) /
    ((Real.exp (2 * Real.pi * x) - 1 : ℝ) : ℂ)

def admissible (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ F 0 = 0 ∧
  (∀ x : ℝ, (F x).im = 0) ∧
  Tendsto (fun x : ℝ => Real.exp (F x).re / (x * Real.log x)) atTop (𝓝 1) ∧
  Tendsto (fun y : ℝ => ‖F (y * Complex.I)‖ / Real.exp (2 * Real.pi * |y|))
    (comap abs atTop) (𝓝 0) ∧
  IntegrableOn (kernel F) (Set.Ioi 0) ∧
  (∫ x in Set.Ioi (0 : ℝ), kernel F x) = (Real.log (4 * Real.pi ^ 2) : ℂ)

def interpolates (F : ℂ → ℂ) : Prop :=
  ∀ n : ℕ, F ((n : ℂ) + 1) = (Real.log (Nat.nth Nat.Prime n) : ℂ)

/-! 第一个扰动保持全部整数值，第二个扰动改变第一项。
两者独立于待插值函数，且对任意函数保持积分核。 -/
def perturbation (P : ℂ → ℂ) : Prop :=
  Differentiable ℂ P ∧
  Tendsto (fun x : ℝ => ‖P x‖) atTop (𝓝 0) ∧
  Tendsto (fun y : ℝ => ‖P (y * Complex.I)‖) (comap abs atTop) (𝓝 0) ∧
  (∀ F : ℂ → ℂ, kernel (F + P) = kernel F) ∧
  (∀ F : ℂ → ℂ, admissible F → admissible (F + P))

theorem main :
    (∃ P : ℂ → ℂ, perturbation P ∧ P (1 / 2) ≠ 0 ∧
      (∀ n : ℤ, P n = 0) ∧
      (∀ F : ℂ → ℂ, interpolates F → interpolates (F + P))) ∧
    (∃ Q : ℂ → ℂ, perturbation Q ∧ Q 1 ≠ 0) := by
  sorry

end OMA.S_mo_340080_c2
