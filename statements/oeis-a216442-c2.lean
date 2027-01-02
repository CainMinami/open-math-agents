-- corrects: oeis-a216442
import Mathlib

/-!
# OEIS A216442 与 A004050 的重复表示

原文 https://oeis.org/A216442 将两列中具有多种表示的整数集合进行比较。
这里把 https://oeis.org/A004050 的有限性也列为待证结论。父题只陈述后半句，
由一个二项和的重复表示同加任意 5 的幂即可推出。两列都允许零指数，
不同的表示也可以共用某个指数。
-/

namespace OMA.S_oeis_a216442_c2

theorem main :
    Set.Finite {n : ℕ | ∃ i j i' j' : ℕ, (i, j) ≠ (i', j') ∧
      2 ^ i + 3 ^ j = n ∧ 2 ^ i' + 3 ^ j' = n} ∧
    Set.Infinite {n : ℕ | ∃ i j k i' j' k' : ℕ, (i, j, k) ≠ (i', j', k') ∧
      2 ^ i + 3 ^ j + 5 ^ k = n ∧ 2 ^ i' + 3 ^ j' + 5 ^ k' = n} := by
  sorry

end OMA.S_oeis_a216442_c2
