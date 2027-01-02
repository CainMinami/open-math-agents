-- corrects: oeis-a103290
import Mathlib

/-!
# OEIS A103290

采用 https://oeis.org/A103290 所列的初值和五阶递推式独立定义序列。
主定理给出条目标题中的闭式，乘以 6 以表达精确相等。
-/

namespace OMA.S_oeis_a103290_c2

def a : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 10
  | 4 => 32
  | n + 5 => 5 * a (n + 4) - 10 * a (n + 3) + 10 * a (n + 2) - 5 * a (n + 1) + a n

theorem main : ∀ n : ℕ, 6 * a n = (n : ℤ) * (n - 1) * (n ^ 2 - n + 4) := by
  sorry

end OMA.S_oeis_a103290_c2
