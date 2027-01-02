-- corrects: mo-366715
import Mathlib

/-!
# Cipolla 算法顺序搜索的无条件上界

对每个奇素数和每个非零平方输入，给出从零起首个成功下标的统一
次线性上界。用四次幂表达 3/4 次幂量级，避免实数取整。
这是对原题中无条件界问题的回答，未断言 GRH 下的对数平方界。

https://mathoverflow.net/questions/366715
-/

namespace OMA.S_mo_366715_c2

theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ a : ZMod p, a ≠ 0 → IsSquare a →
    ∃ x : ℕ, ¬ IsSquare ((x : ZMod p) ^ 2 - a) ∧
      (∀ y : ℕ, y < x → IsSquare ((y : ZMod p) ^ 2 - a)) ∧
      (x - 2) ^ 4 ≤ 3 * p ^ 3 := by
  sorry

end OMA.S_mo_366715_c2
