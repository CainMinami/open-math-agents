-- corrects: mo-238162
import Mathlib

/-!
# Hilbert transform and rational multipliers
https://mathoverflow.net/questions/238162

A convergent solution method. B is the bounded normalized residual.
Average the iterates of I - B*B, starting with arbitrary data on a
bounded interval and zero outside. The resulting limits are exactly
all the solutions, with a single interval working for every solution.
-/
namespace OMA.S_mo_238162_c2
open MeasureTheory Filter
open scoped FourierTransform Topology
noncomputable section

abbrev L2 := Lp ℂ 2 (volume : Measure ℝ)
abbrev Op := L2 →L[ℂ] L2
def symbol (x : ℝ) : ℂ := if x < 0 then Complex.I else -Complex.I
def step (B : Op) : Op := 1 - (ContinuousLinearMap.adjoint B).comp B

theorem main : ∀ (P Q : Polynomial ℂ) (_ : ∀ x : ℝ, Q.eval (x : ℂ) ≠ 0),
    let R := fun x : ℝ => P.eval (x : ℂ) / Q.eval (x : ℂ)
    (∀ A : ℝ, ∃ b : ℝ, ∀ x : ℝ, b ≤ |x| → A ≤ ‖R x‖) →
    ∃ (H B : Op) (r : ℝ), 0 < r ∧
      (∀ f : L2, ∀ᵐ ξ : ℝ, (𝓕 (H f) : L2) ξ = symbol ξ * (𝓕 f : L2) ξ) ∧
      (∀ f : L2, ∀ᵐ x : ℝ, B f x =
        (H f x - R x * f x) / (2 * (1 + (‖R x‖ : ℂ)))) ∧
      (∀ u : L2, ∃ f : L2, Tendsto (birkhoffAverage ℂ (step B) id · u) atTop (𝓝 f) ∧
        ∀ᵐ x : ℝ, H f x = R x * f x) ∧
      (∀ f : L2, (∀ᵐ x : ℝ, H f x = R x * f x) ↔
        ∃ u : L2, (∀ᵐ x : ℝ, r ≤ |x| → u x = 0) ∧
          Tendsto (birkhoffAverage ℂ (step B) id · u) atTop (𝓝 f)) := by sorry

end
end OMA.S_mo_238162_c2
