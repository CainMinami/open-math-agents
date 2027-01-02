-- corrects: oeis-a247940
import Mathlib

/-!
# OEIS A247940 的非退化 Lucas 序列猜想

Zhi-Wei Sun 于 2014 年 9 月 27 日在 https://oeis.org/A247940 提出此猜想。
本修订仅排除使序列在 2 和 0 之间交替的退化参数 A = 0。
保留负整数参数、模 6 限制和对每个正整数 n 的无穷多解要求。
-/

namespace OMA.S_oeis_a247940_c2

def v (A : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => A
  | n + 2 => A * v A (n + 1) + v A n

theorem main : ∀ A : ℤ, A ≠ 0 → ¬ A ≡ 3 [ZMOD 6] → ∀ n : ℕ, 0 < n →
    Set.Infinite {m : ℕ | 0 < m ∧ ((m : ℤ) + n) ∣ v A m + v A n} := by
  sorry

end OMA.S_oeis_a247940_c2
