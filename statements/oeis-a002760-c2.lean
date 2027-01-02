-- corrects: oeis-a002760
import Mathlib

/-!
# A002760 中的连续整数

来源 https://oeis.org/A002760 （OEIS Foundation, CC BY-SA 4.0）。
原形式化由 @connoranderson 提供。保留从 0 开始的数列，将起始对 (0, 1)
与唯一的正整数连续对 (8, 9) 一并分类。
-/

namespace OMA.S_oeis_a002760_c2

/-- A002760 是自然数平方与立方的并集。 -/
def squareOrCube (n : ℕ) : Prop :=
  (∃ a : ℕ, n = a ^ 2) ∨ (∃ a : ℕ, n = a ^ 3)

theorem main : ∀ n : ℕ, (squareOrCube n ∧ squareOrCube (n + 1)) ↔ n = 0 ∨ n = 8 := by
  sorry

end OMA.S_oeis_a002760_c2
