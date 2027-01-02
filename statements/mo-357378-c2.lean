-- corrects: mo-357378
import Mathlib

/-!
# Cohn 的方程与相邻整数的立方和

原题 https://mathoverflow.net/questions/357378 的数学部分。
按原帖首段使用平方方程。两个等价式分别完整刻画曲线的整数点和
相邻整数立方和为平方的全部情形，第二式对应第一式中 a 为奇数的情形。
-/

namespace OMA.S_mo_357378_c2

theorem main :
    (∀ a y : ℤ, y ^ 2 = a ^ 3 + 3 * a ↔
      (a = 0 ∧ y = 0) ∨ (a = 1 ∧ (y = 2 ∨ y = -2)) ∨
      (a = 3 ∧ (y = 6 ∨ y = -6)) ∨ (a = 12 ∧ (y = 42 ∨ y = -42))) ∧
    (∀ x z : ℤ, x ^ 3 + (x + 1) ^ 3 = z ^ 2 ↔
      (x = 0 ∧ (z = 1 ∨ z = -1)) ∨ (x = 1 ∧ (z = 3 ∨ z = -3))) := by sorry

end OMA.S_mo_357378_c2
