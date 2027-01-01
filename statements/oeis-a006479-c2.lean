-- corrects: oeis-a006479
import Mathlib

/-!
# A006479 — Fibonacci 搜索的方差
https://oeis.org/A006479

在 F(n) − 1 个有序键中等概率成功查找。阶数 n+2 的根比较第 F(n+1)
个键，两侧分别有 F(n+1) − 1 和 F(n) − 1 个键。每次进入子树多一次比较。
阶数 0 是空表延拓。若有 N > 0 个键，方差为 a(n)/N − (S/N)²，
其中 S 为比较次数总和，a(n) 为原始二阶矩的分子。
-/

namespace OMA.S_oeis_a006479_c2

/-- 按键的顺序列出每次成功搜索的比较次数。 -/
def costs : ℕ → List ℤ
  | 0 | 1 | 2 => []
  | n + 3 => (costs (n + 2)).map (· + 1) ++
      (1 :: (costs (n + 1)).map (· + 1))

def a (n : ℕ) : ℤ := ((costs n).map (fun x => x ^ 2)).sum

/-- A001629 -/
def u : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | n + 2 => u (n + 1) + u n + Nat.fib (n + 1)

/-- A001628(n−1)，在 n = 0 处取零。 -/
def v : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => v (n + 1) + v n + u (n + 3)

theorem main : ∀ n : ℕ, a n = -3 - 2 * u (n + 2) - 3 * u (n + 1)
    + 2 * v n + (Nat.fib (n + 5) : ℤ) := by sorry

end OMA.S_oeis_a006479_c2
