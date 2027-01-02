-- corrects: oeis-a034267
import Mathlib

/-!
Mathar 的 A034267 递推猜想。采用 A034261 的双重求和公式定义数组，
将原式的 i 和 j 均改为从 0 开始计数。内层求和有 h - 1 项。
https://oeis.org/A034261
https://oeis.org/A034267
-/

namespace OMA.S_oeis_a034267_c2

def B (x y : ℕ) : ℕ := (x + y).choose y

def f (h k : ℕ) : ℕ :=
  (h + k).choose (k + 1) +
    ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (h - 1),
      B i (j + 1) * B (h - 2 - i) (k - j)

def a (n : ℕ) : ℚ := f n n

theorem main : ∀ n : ℕ, 2 ≤ n →
    -(((n : ℚ) + 2) * (11 * (n : ℚ) - 7)) * a n +
    2 * (23 * (n : ℚ)^2 + 44 * n + 30) * a (n - 1) -
    4 * ((n : ℚ) + 5) * (2 * (n : ℚ) - 3) * a (n - 2) = 0 := by
  sorry

end OMA.S_oeis_a034267_c2
