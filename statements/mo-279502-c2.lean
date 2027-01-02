-- corrects: mo-279502
import Mathlib

/-!
MathOverflow 279502. For an arbitrary prescribed positive parameter,
does the equation admit a nonconstant continuous real solution?
A negative answer to this universal question need not classify all parameters.
https://mathoverflow.net/questions/279502
-/

namespace OMA.S_mo_279502_c2

theorem main : ∀ a : ℝ, 0 < a → ∃ F : ℝ → ℝ, Continuous F ∧ F 1 ≠ 0 ∧
    (∀ x : ℝ, F x / F 1 = 2 * F ((1 + x) ^ 2 / (4 * a)) - F (x / a)) ∧
    ∃ x y : ℝ, F x ≠ F y := by sorry

end OMA.S_mo_279502_c2
