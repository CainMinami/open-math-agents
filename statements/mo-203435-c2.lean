-- corrects: mo-203435
import Mathlib

/-!
MathOverflow 203435 (https://mathoverflow.net/questions/203435).
Parametrize all integral points by primitive lines through (-2,0,0).
For direction (c,a,b) the second intersection has parameter 4c/D.
Primitivity makes the single divisibility test necessary and sufficient.
-/

namespace OMA.S_mo_203435_c2

theorem main : ∀ x y z : ℤ, x ^ 2 = 4 + 8 * y ^ 2 + 13 * z ^ 2 ↔
    (x = -2 ∧ y = 0 ∧ z = 0) ∨
    ∃ c a b : ℤ, c ≠ 0 ∧
      (∀ t : ℤ, t ∣ c → t ∣ a → t ∣ b → t ∣ 1) ∧
      let D := c ^ 2 - 8 * a ^ 2 - 13 * b ^ 2
      D ≠ 0 ∧ D ∣ 4 * c ∧
      let k := 4 * c / D
      x = k * c - 2 ∧ y = k * a ∧ z = k * b := by sorry

end OMA.S_mo_203435_c2
