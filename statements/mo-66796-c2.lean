-- corrects: mo-66796
import Mathlib.Init

/-!
Mignotte's paper on Pethő's cubics, https://mathoverflow.net/questions/66796
Credit: @pankajarm
Partial answer for the cubic equation studied by RandomVisitor.
For every integer n ≥ 10, we classify all solutions of Φₙ(x,y) = 1 with
−1 ≤ y ≤ 1. Factoring in the cases y = −1 and y = 1 gives four solutions
in the strip altogether. Larger |y| and the use of logarithms are left open.
-/

namespace OMA.S_mo_66796_c2

def cubic (n x y : Int) : Int :=
  x ^ 3 - n * x ^ 2 * y - (n + 1) * x * y ^ 2 - y ^ 3

theorem main : ∀ n x y : Int, 10 ≤ n → -1 ≤ y → y ≤ 1 →
    (cubic n x y = 1 ↔
      (y = -1 ∧ (x = 0 ∨ x = 1 ∨ x = -n - 1)) ∨ (y = 0 ∧ x = 1)) := by sorry

end OMA.S_mo_66796_c2
