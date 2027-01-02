-- corrects: oeis-a295113
import Mathlib

/-!
https://oeis.org/A295113 的猜想。A295112 按条目的 Mathematica 程序
求和至 ⌊n/2⌋，首项为 -1。legendreSym p m 表示 (m/p)。
OEIS 给出的模数是 p²，而 Sun 的 https://arxiv.org/abs/1801.08905
式 (5.3) 写的是 p。这里保留 OEIS 原文的模数。
-/

namespace OMA.S_oeis_a295113_c2

def A295112 (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n / 2 + 1),
    (Nat.choose n (2 * k) : ℚ) * (Nat.choose (2 * k) k : ℚ) / (2 * (k : ℚ) - 1)

def a (n : ℕ) : ℚ :=
  (∑ k ∈ Finset.range n, (8 * (k : ℚ) + 9) * (A295112 k) ^ 2) / (n : ℚ)

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, a n = (z : ℚ)) ∧
    (∀ p : ℕ, ∀ [Fact p.Prime], Odd p →
      ∃ z : ℤ, a p = (z : ℚ) ∧
        z ≡ 24 + 10 * legendreSym p (-1) - 18 * legendreSym p 3 -
          9 * legendreSym 3 (p : ℤ) [ZMOD (p : ℤ) ^ 2]) := by sorry

end OMA.S_oeis_a295113_c2
