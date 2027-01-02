-- corrects: oeis-a226302
import Mathlib

/-!
# A226302 与 R. J. Mathar 的递推猜想

https://oeis.org/A226302
按 Erickson 与 Ruskey（https://arxiv.org/abs/1304.0070，式 (1)、(2)）定义
榻榻米覆盖的计数多项式 VH 和商 P。求和下标从原文的 i 改为 j = i - 1。
先在整数多项式环中作首一除法，再代入 -1。原文猜想 2 的生成函数不参与定义。
序列从 n = 2 开始，故含 a(n - 5) 的递推从 n = 7 开始。
-/

namespace OMA.S_oeis_a226302_c2

open Polynomial Finset

noncomputable def S (k : ℕ) : ℤ[X] := ∏ i ∈ Ioc 0 k, (1 + X ^ i)

noncomputable def VH (n : ℕ) : ℤ[X] :=
  2 * (∑ j ∈ range ((n - 1) / 2), S (n - 3 - j) * S j * X ^ (n - 2 - j))
    + S ((n - 2) / 2) ^ 2

/-- 式 (2) 的乘积。指数超过 n 时，所有剩余因子均为 S 0 = 1。 -/
noncomputable def D (n : ℕ) : ℤ[X] :=
  ∏ j ∈ range n, S ((n - 2) / 2 ^ (j + 1))

noncomputable def P (n : ℕ) : ℤ[X] := VH n /ₘ D n

noncomputable def a (n : ℕ) : ℤ := (P n).eval (-1)

theorem main : ∀ n : ℕ, 7 ≤ n →
    (-(n : ℤ) + 2) * a n + (-(n : ℤ) + 2) * a (n - 1)
      + 2 * (3 * (n : ℤ) - 11) * a (n - 2) + 2 * (3 * (n : ℤ) - 14) * a (n - 3)
      + 4 * (-2 * (n : ℤ) + 9) * a (n - 4) + 8 * (-(n : ℤ) + 6) * a (n - 5) = 0 := by
  sorry

end OMA.S_oeis_a226302_c2
