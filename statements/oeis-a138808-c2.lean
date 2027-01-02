-- corrects: oeis-a138808
import Mathlib

/-!
# A138808 的行和上界及全部取等情形

https://oeis.org/A138808 中 R. J. Mathar 的猜想断言，A010766 的第 n 行之和
是 a(n) 的上界。按条目中 n = 8 的例子，计数取所有正因子分解对应矩形的并集。
https://oeis.org/A010766 的第 k 列为 ⌊n/k⌋。

第一项保留原猜想。第二项是本版的加强，给出该上界恰好取等的全部正整数。
-/

namespace OMA.S_oeis_a138808_c2

/-- 至少落在一个面积为 n 的正整数边长矩形内的正整点数。 -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun xy : ℕ × ℕ => ∃ p ∈ Nat.divisors n, xy.1 ≤ p ∧ xy.2 ≤ n / p)).card

theorem main : ∀ n : ℕ, 1 ≤ n →
    a n ≤ ∑ k ∈ Finset.Icc 1 n, n / k ∧
    (a n = ∑ k ∈ Finset.Icc 1 n, n / k ↔ n ∈ ({1, 2, 3, 4, 6, 8, 12, 24} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a138808_c2
