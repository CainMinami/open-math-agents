-- corrects: oeis-a217448
import Mathlib

/-!
# OEIS A217448

来源 https://oeis.org/A217448

原猜想断言数列在每个正整数处都有定义。这里直接刻画最小正位移，
并纳入原条目给出的两个例值。阶乘位移只能保证有解，不能确定这两个最小值。
第二个例子中按定义使用 170 + 404274 = 404444。
-/

namespace OMA.S_oeis_a217448_c2

/-- 使 A089120 在 n 和 n + k 处取值相同的全部正位移 k。 -/
def shifts (n : ℕ) : Set ℕ :=
  {k | 0 < k ∧ Nat.minFac (1 + n ^ 2) = Nat.minFac (1 + (n + k) ^ 2)}

/-- A217448 在正整数上处处存在，且在原条目的两个例子中取指定的最小值。 -/
theorem main :
    ∃ a : ℕ+ → ℕ, (∀ n : ℕ+, IsLeast (shifts n) (a n)) ∧
      a 10 = 404 ∧ a 170 = 404274 := by sorry

end OMA.S_oeis_a217448_c2
