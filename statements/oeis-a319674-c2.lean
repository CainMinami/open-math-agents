-- corrects: oeis-a319674
import Mathlib

/-!
Bill McEachen 在 https://oeis.org/A319674 提出的两条猜想（2024-12-19）。
采用 2025-01-04 存档中的原文，正值分支尚无限制 n > 1。
https://github.com/oeis/oeisdata/blob/1c25a0ea467933c91b26dab11e005fc5331129a2/seq/A319/A319674.seq
从首项 n = 1 开始。每个符号分支的 otherwise 表示 n 未出现在对应序列中。
两个辅助序列都从 m = 1 开始。所有除以 2 的猜想等式均在有理数域中解释。
-/

namespace OMA.S_oeis_a319674_c2

def a (n : ℕ) : ℤ := ∑ i ∈ Finset.Icc 1 n, (i : ℤ) * (-1) ^ ((i - 1) / 3)

/-- 依次枚举模 6 余 2 或 4 的自然数。 -/
def A047235 (m : ℕ) : ℕ :=
  6 * ((m - 1) / 2) + 2 + 2 * ((m - 1) % 2)

/-- 依次枚举模 6 余 1 或 5 的自然数。 -/
def A007310 (m : ℕ) : ℕ :=
  6 * ((m - 1) / 2) + 1 + 4 * ((m - 1) % 2)

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (0 < a n →
        (∀ m : ℕ, 1 ≤ m → A047235 m = n →
            (a n : ℚ) = (n : ℚ) / 2 + 2 * ((m % 2 : ℕ) : ℚ)) ∧
        ((∀ m : ℕ, 1 ≤ m → A047235 m ≠ n) → (a n : ℚ) = 3 * ((n : ℚ) + 1) / 2)) ∧
      (a n < 0 →
        (∀ m : ℕ, 1 ≤ m → A007310 m = n →
            (a n : ℚ) = 1 + (1 - (n : ℚ)) / 2 + 2 * (((m % 2 : ℕ) : ℚ) - 1)) ∧
        ((∀ m : ℕ, 1 ≤ m → A007310 m ≠ n) → (a n : ℚ) = -3 * (n : ℚ) / 2)) := by
  sorry

end OMA.S_oeis_a319674_c2
