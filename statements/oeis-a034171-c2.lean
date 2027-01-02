-- corrects: oeis-a034171
import Mathlib

/-!
# OEIS A034171 的模素数平方同余

来源 https://oeis.org/A034171 。沿用 Peter Bala 指定的起始下标 1。
依社区评审，将例外解释为模 p² 的剩余类。因此 p = 7 时，50 和 1 同属例外。
-/

namespace OMA.S_oeis_a034171_c2

/-- OEIS 从下标 0 开始的原序列。 -/
def entry (n : ℕ) : ℕ :=
  (3 ^ n * ∏ k ∈ Finset.range (n + 1), (3 * k + 1)) / Nat.factorial (n + 1)

/-- 猜想从下标 1 开始计数。 -/
def a (n : ℕ) : ℕ :=
  entry (n - 1)

/-- 例外由 n 的最低两位 p 进制数字决定。 -/
def excluded (p n : ℕ) : Prop :=
  ∃ m k : ℕ, m ≤ (p - 1) / 3 ∧ 1 ≤ k ∧ k ≤ (p - 1) / 3 ∧
    n ≡ m * p + k [MOD p ^ 2]

theorem main :
    ∀ p n : ℕ, p.Prime → p ≡ 1 [MOD 3] → 0 < n → ¬ excluded p n →
      a (p * n) ≡ a n [MOD p ^ 2] := by sorry

end OMA.S_oeis_a034171_c2
