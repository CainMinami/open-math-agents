-- corrects: mo-510869
import Mathlib

/-!
MathOverflow 510869, Question 3 (https://mathoverflow.net/questions/510869).
排除三种两两抵消的情形，包括两边的立方和同时为零的情形。
-/

namespace OMA.S_mo_510869_c2

theorem main : ∃ x y z : ℚ, x ≠ z ∧ x ≠ 1 ∧ x ≠ -y ∧ z ≠ -1 ∧
    x ^ 3 + y ^ 3 = z ^ 3 + 1 ∧ IsSquare (x * y * z) ∧
    ¬ IsSquare x ∧ ¬ IsSquare y ∧ ¬ IsSquare z := by
  sorry

end OMA.S_mo_510869_c2
