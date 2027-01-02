-- corrects: mo-38422
import Mathlib

/-!
MathOverflow 38422, zero distribution question.
https://mathoverflow.net/questions/38422

We give a negative answer to the general analogy via the directional
restriction in Alexandre Eremenko's answer. For purely imaginary exponents
the zeros of a nonzero exponential sum lie in a horizontal strip, so only
the two real directions are possible at infinity. An entire function of
exponential type can instead have zeros arbitrarily far up the imaginary axis.
This addresses the zero distribution question independently of sampling.
-/
namespace OMA.S_mo_38422_c2

def ExpType (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
    ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖)

def ImaginaryExpPoly (f : ℂ → ℂ) : Prop :=
  ∃ (s : Finset ℝ) (c : ℝ → ℂ), ∀ z : ℂ,
    f z = ∑ t ∈ s, c t * Complex.exp (Complex.I * t * z)

theorem main :
    (∀ f : ℂ → ℂ, ImaginaryExpPoly f → f ≠ 0 →
      ExpType f ∧ ∃ B : ℝ, ∀ z : ℂ, f z = 0 → |z.im| ≤ B) ∧
    (∃ f : ℂ → ℂ, ExpType f ∧ f ≠ 0 ∧
      ∀ B : ℝ, ∃ y : ℝ, B < y ∧ f (Complex.I * y) = 0) := by sorry

end OMA.S_mo_38422_c2
