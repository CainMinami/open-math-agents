-- corrects: oeis-a163250
import Mathlib

/-!
# OEIS A163250

https://oeis.org/A163250

从 Wesley Ivan Hurt 的二项式双重和出发，证明 Bill McEachen 猜想的递推式，
并验证该和对每个下标都等于条目标题给出的 Fibonacci 闭式。
内层只需取 i ≤ k，因为原式中 i > k 时二项式的下标为负，系数为零。
闭式移项后写成加法等式，以排除自然数减法截断的影响。
-/

namespace OMA.S_oeis_a163250_c2

def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range (k + 1),
    i ^ 2 * Nat.choose (n - 1 - k) (k - i)

theorem main :
    (∀ n : ℕ, n > 2 → a n = (n - 1) ^ 2 + a (n - 1) + a (n - 2)) ∧
    (∀ n : ℕ, a n + (n ^ 2 + 4 * n + 8) = Nat.fib (n + 6)) := by
  sorry

end OMA.S_oeis_a163250_c2
