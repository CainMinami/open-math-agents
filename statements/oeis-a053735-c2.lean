-- corrects: oeis-a053735
import Mathlib

/-!
Omar E. Pol 在 https://oeis.org/A053735 中的三角形观察，2015 年已列为陈述。
沿用父版（@agchua）的行编号。这里加强为整行前缀恒等式，并给出每行
数位和的生成函数，其各次幂的系数记录对应数值出现的次数。
-/
namespace OMA.S_oeis_a053735_c2

/-- A053735(n): the sum of the digits of n written in base 3. -/
def a (n : ℕ) : ℕ := (Nat.digits 3 n).sum

/-- A025192: a(0) = 1, a(n) = 2*3^(n-1) for n >= 1. -/
def A025192 : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * 3 ^ n

/-- The position at which row r of the triangle starts (rows of lengths A025192). -/
def rowStart (r : ℕ) : ℕ := ∑ q ∈ Finset.range r, A025192 q

/-- Entry i of row r of the triangle (0 <= i < A025192(r)). -/
def T (r i : ℕ) : ℕ := a (rowStart r + i)

/-- A173523(n) = 1 + A053735(n-1), offset 1. -/
def A173523 (n : ℕ) : ℕ := 1 + a (n - 1)

theorem main : T 0 0 = 0 ∧
    (∀ k : ℕ, A025192 (k + 1) = 2 * 3 ^ k ∧
      (∀ i : ℕ, i < 2 * 3 ^ k →
        T (k + 1) i = a (3 ^ k + i) ∧ T (k + 1) i = A173523 (i + 1)) ∧
      ∀ x : ℕ, (∑ i ∈ Finset.range (A025192 (k + 1)), x ^ T (k + 1) i) =
        (x + x ^ 2) * (1 + x + x ^ 2) ^ k) ∧
    ∀ n : ℕ, 1 ≤ n → ∃ K : ℕ, ∀ r : ℕ, K ≤ r →
      n - 1 < A025192 r ∧ T r (n - 1) = A173523 n := by sorry

end OMA.S_oeis_a053735_c2
