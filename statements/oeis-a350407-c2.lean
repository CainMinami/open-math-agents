-- corrects: oeis-a350407
import Mathlib

/-!
# OEIS A350407 的超同余

来源 https://oeis.org/A350407 （Peter Bala，2023 年 4 月 16 日）。

采用条目中的有限和公式。将生成函数写为
`(1 - x)^n (1 - x^5)^(-n)`，第二个因子的第 `5k` 次项
与第一个因子的第 `n - 5k` 次项相乘即得此式，
其中 `n - 5k` 和 `n - k` 同奇偶，`5k > n` 时对应的二项式系数为零。

原猜想在素数 5 处失效，因为 `a(5) - a(1) = 5`。
本修订保留所有其他奇素数和任意正整数 n、r。
-/

namespace OMA.S_oeis_a350407_c2

/-- A350407，即 (1 + x + x² + x³ + x⁴)^(-n) 的 xⁿ 系数。 -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℤ) ^ (n - k) * (Nat.choose (n - 1 + k) k : ℤ) * (Nat.choose n (5 * k) : ℤ)

theorem main :
    ∀ n r p : ℕ, 1 ≤ n → 1 ≤ r → p.Prime → 3 ≤ p → p ≠ 5 →
      a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (2 * r)] := by
  sorry

end OMA.S_oeis_a350407_c2
