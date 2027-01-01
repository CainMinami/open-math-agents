-- corrects: mo-337425
import Mathlib

/-!
MathOverflow 337425 asks whether the unnormalized L² norm for the periodic
Kolmogorov advection-diffusion equation is bounded by exp (-√ν t).
For every classical solution with the prescribed trace the bound fails
throughout a short interval of positive times, including for ν = 0.04.
This concerns the stated prefactor one. It leaves estimates with a larger
prefactor open. The coordinates of u are (t, x, y).
-/

namespace OMA.S_mo_337425_c2

open Real

def IsSolution (ν : ℝ) (u : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn u {p | 0 ≤ p.1} ∧
  (∀ t : ℝ, 0 ≤ t → ∀ x y : ℝ,
    u (t, x + 2 * π, y) = u (t, x, y) ∧
    u (t, x, y + 2 * π) = u (t, x, y)) ∧
  (∀ x y : ℝ, u (0, x, y) = sin x) ∧
  ∀ t : ℝ, 0 < t → ∀ x y : ℝ,
    let T := fun s => u (s, x, y)
    let X := fun a => u (t, a, y)
    let Y := fun b => u (t, x, b)
    DifferentiableAt ℝ T t ∧
    DifferentiableAt ℝ X x ∧ DifferentiableAt ℝ (deriv X) x ∧
    DifferentiableAt ℝ Y y ∧ DifferentiableAt ℝ (deriv Y) y ∧
    deriv T t + sin y * deriv X x =
      ν * (deriv (deriv X) x + deriv (deriv Y) y)

theorem main :
    ∀ ν : ℝ, 0 < ν → ∀ u : ℝ × ℝ × ℝ → ℝ, IsSolution ν u →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
        exp (-√ν * t) < √(∫ x in -π..π, ∫ y in -π..π, u (t, x, y) ^ 2) := by
  sorry

end OMA.S_mo_337425_c2
