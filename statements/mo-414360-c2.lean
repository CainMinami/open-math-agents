-- corrects: mo-414360
import Mathlib

/-!
# 非交换、可逆元只有 1 的左 duo 环是否存在？

原题 https://mathoverflow.net/questions/414360

这里用逐元素条件表达对每个 a 都有 aR ⊆ Ra。
Ring 给出结合律和乘法单位元，Nontrivial 排除零环。
-/

namespace OMA.S_mo_414360_c2

theorem main : ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R),
    (∃ x y : R, x * y ≠ y * x) ∧
    (∀ a b : R, ∃ c : R, a * b = c * a) ∧
    (∀ u : Rˣ, u = 1) := by
  sorry

end OMA.S_mo_414360_c2
