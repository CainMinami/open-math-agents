-- corrects: mo-417927
import Mathlib

/-!
A pde inequality, https://mathoverflow.net/questions/417927
Credit: @pankajarm
Partial answer: the one-dimensional case, M = the circle ℝ/ℤ, where yes: an L² bound of g already
gives a C⁰ bound of f. Functions on M are 1-periodic functions on ℝ and Δ = -d²/dx², as in the
question. If f ≥ 0 is C², g is continuous and Δf ≤ g f - f², then ‖f‖_p ≤ ‖g‖_p for every integer
p ≥ 2, and f ≤ ‖g‖₂ + ‖g‖₂²/8 everywhere.
The six-dimensional manifold of the question is not covered.
-/

namespace OMA.S_mo_417927_c2

theorem main :
    ∀ f f' f'' g : ℝ → ℝ,
      (∀ x, f (x + 1) = f x) → (∀ x, g (x + 1) = g x) →
      (∀ x, HasDerivAt f (f' x) x) → (∀ x, HasDerivAt f' (f'' x) x) →
      Continuous f'' → Continuous g → (∀ x, 0 ≤ f x) →
      (∀ x, -f'' x ≤ g x * f x - f x ^ 2) →
      (∀ p : ℕ, 2 ≤ p → ∫ x in (0 : ℝ)..1, f x ^ p ≤ ∫ x in (0 : ℝ)..1, |g x| ^ p) ∧
      (∀ x, f x ≤ Real.sqrt (∫ y in (0 : ℝ)..1, g y ^ 2) + (∫ y in (0 : ℝ)..1, g y ^ 2) / 8) := by sorry

end OMA.S_mo_417927_c2
