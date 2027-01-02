-- corrects: oeis-a026377
import Mathlib

/-!
Mathar 在 https://oeis.org/A026377 提出的递推式使用从零开始的下标。
原条目从 2 开始，故此处 a n 对应原条目的第 n+2 项。
-/
namespace OMA.S_oeis_a026377_c2

/-- A026374 三角阵。以整数作列标，首行两侧补零，递推自动保持两端为 1。 -/
def T : ℕ → ℤ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => T 0 (k - 1) + T 0 k
  | n + 2, k => T (n + 1) (k - 1) + T (n + 1) k +
      (if n % 2 = 0 then T n (k - 1) else 0)

/-- A026377 从 1, 9, 58, 330, … 开始，首项下标为 0。 -/
def a (n : ℕ) : ℤ := T (2 * (n + 2)) n

theorem main : ∀ n : ℕ, 2 ≤ n →
    (n : ℤ) * (n + 4) * a n - 3 * ((n : ℤ) + 2) * (2 * n + 3) * a (n - 1)
      + 5 * ((n : ℤ) + 2) * (n + 1) * a (n - 2) = 0 := by sorry

end OMA.S_oeis_a026377_c2
