-- corrects: oeis-a005819
import Mathlib

/-!
# OEIS A005819

采用 Dulucq 博士论文第 II.41–II.43 页式 (1)–(3) 中的语言 D。
扫描件见 https://oeis.org/A005819/a005819.pdf 。
斜率 x 为有理数，分子 p 和正分母 q = x.den 已经互素。
截距为 r / q。相邻整数点的高度取整后作差，得到长度为 n 的词。
-/

namespace OMA.S_oeis_a005819_c2

/-- 字母用整数表示。当 0 < x < 1 时，每个差只能是 0 或 1。 -/
def word (n : ℕ) (x y : ℚ) : Fin n → ℤ :=
  fun k => ⌊((k.val : ℚ) + 1) * x + y⌋ - ⌊(k.val : ℚ) * x + y⌋

/-- 用集合计数，从不同直线得到的相同词只保留一次。 -/
def language (n : ℕ) : Set (Fin n → ℤ) :=
  {w | ∃ x : ℚ, 0 < x ∧ x < 1 ∧ x.den ≤ n ∧
    ∃ r : ℕ, r < x.den ∧ w = word n x ((r : ℚ) / x.den)}

theorem main : ∀ n : ℕ, 2 ≤ n →
    (language n).ncard + 1 = ∑ i ∈ Finset.Icc 1 n, (n - i + 1) * Nat.totient i := by
  sorry

end OMA.S_oeis_a005819_c2
