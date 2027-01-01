-- corrects: mo-252059
import Mathlib

/-!
# Quotients of arguments of algebraic numbers

MathOverflow 252059, https://mathoverflow.net/questions/252059

We give an exact parametrization by pairs of real algebraic numbers in the
closed unit interval [-1,1], and prove stability under fractional linear
transformations with integer coefficients (thus also rational coefficients
after clearing denominators).
-/

namespace OMA.S_mo_252059_c2

open Real

def X : Set ℝ :=
  {r | ∃ θ φ : ℝ, IsAlgebraic ℚ (Complex.exp (θ * Complex.I)) ∧
    IsAlgebraic ℚ (Complex.exp (φ * Complex.I)) ∧ θ ∈ Set.Ioc (-π) π ∧
    φ ∈ Set.Ioc (-π) π ∧ φ ≠ 0 ∧ r = θ / φ}

theorem main :
    X = {r : ℝ | ∃ x y : ℝ, IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y ∧
      x ∈ Set.Icc (-1) 1 ∧ y ∈ Set.Icc (-1) 1 ∧ y ≠ 0 ∧
      r = arcsin x / arcsin y} ∧
    (∀ r ∈ X, ∀ a b c d : ℤ, (c : ℝ) * r + d ≠ 0 →
      ((a : ℝ) * r + b) / ((c : ℝ) * r + d) ∈ X) := by
  sorry

end OMA.S_mo_252059_c2
