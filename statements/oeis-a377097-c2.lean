-- corrects: oeis-a377097
import Mathlib

/-!
# OEIS A377097

来源 https://oeis.org/A377097 。采用 Paul D. Hanna 在示例末尾给出的带符号猜想，
补回公式 (3) 遗漏的因子 (-1)^n。保留两条定义条件和数列的两个初值。
-/

namespace OMA.S_oeis_a377097_c2

open PowerSeries

theorem main :
    ∃ A : PowerSeries ℚ, constantCoeff A = 1 ∧ coeff 1 A = 1 ∧
      (∀ n : ℕ, 1 ≤ n → coeff (2 * n) (A ^ (5 * n)) = 5) ∧
      (∀ n : ℕ, 1 ≤ n → coeff (2 * n + 1) (A ^ (5 * n + 2)) =
        coeff (2 * n + 1) (A ^ (5 * n + 3))) ∧
      (∀ n : ℕ, 1 ≤ n → coeff (2 * n + 1) (A ^ (5 * n + 2)) =
        (-1 : ℚ) ^ n * ((5 * n + 3 : ℕ) : ℚ) *
          ∏ k ∈ Finset.Icc 1 n, ((5 * k + 2 : ℕ) : ℚ)) := by
  sorry

end OMA.S_oeis_a377097_c2
