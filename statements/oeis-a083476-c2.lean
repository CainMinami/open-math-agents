-- corrects: oeis-a083476
import Mathlib

/-!
A083476 的强猜想（https://oeis.org/A083476）。

按 https://oeis.org/A083475 的定义，对每个正整数 n，在 n, 2n, …, n² 中
数出十进制回文数。计数为零的正整数 n 按递增顺序组成 A083476。
其中不被 10 整除的项只有有限个，等价于存在一个正整数界，超过此界的
每个非 10 倍数 n 都有一个回文倍数 n * k，其中 1 ≤ k ≤ n。
这里用标准十进制展开，不添加前导零。
-/

namespace OMA.S_oeis_a083476_c2

theorem main : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N < n → ¬ 10 ∣ n →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
      (Nat.digits 10 (n * k)).reverse = Nat.digits 10 (n * k) := by sorry

end OMA.S_oeis_a083476_c2
