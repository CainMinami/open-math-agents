-- corrects: mo-414431
import Mathlib

/-!
Is it unconditionally known that abc conjecture can't fail on a variety?, https://mathoverflow.net/questions/414431
Credit: @pankajarm
Partial answer for the question's example. `f` below is the polynomial of the identity
`(x+z)⁵ + (y-z)⁵ = (-3x+4y)²(x+y)³ + (x+y)·f` (proved here). Unconditionally, every integer point
of the curve `f = 0` has `x+y ∣ 5·(x+z)⁴` and `x+y ∣ 5·(y-z)⁴`, and if `x+y, y-z` are coprime
then `x+y ∣ 5`, i.e. `x+y ∈ {±1, ±5}` (unconditionally, no abc needed).
The general variety attack on abc is not covered.
-/

namespace OMA.S_mo_414431_c2

/-- The polynomial `f` of the question, written with `a = x+z`, `b = y-z`. -/
def f (x y z : ℤ) : ℤ :=
  (x + z) ^ 4 - (x + z) ^ 3 * (y - z) + (x + z) ^ 2 * (y - z) ^ 2 - (x + z) * (y - z) ^ 3
    + (y - z) ^ 4 - (-3 * x + 4 * y) ^ 2 * (x + y) ^ 2

theorem main :
    (∀ x y z : ℤ, (x + z) ^ 5 + (y - z) ^ 5 = (-3 * x + 4 * y) ^ 2 * (x + y) ^ 3 + (x + y) * f x y z) ∧
    ∀ x y z : ℤ, f x y z = 0 →
      ((x + y) ∣ 5 * (x + z) ^ 4 ∧ (x + y) ∣ 5 * (y - z) ^ 4) ∧
      (IsCoprime (x + y) (y - z) → (x + y) ∣ 5) := by sorry

end OMA.S_mo_414431_c2
