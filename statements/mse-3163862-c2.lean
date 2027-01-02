-- corrects: mse-3163862
import Mathlib

/-!
# 给定 N 时，带取整约束的二次方程是否一定有解？

原题 https://math.stackexchange.com/questions/3163862

即使只考虑任意大的正整数 N，且 k 的取值区间非空，题设的同余条件仍不能
保证存在所求的 k。因此仅凭给定的 N 无法保证总能找到解。这里用有理数
精确表示两处取整的参数，整数除法 (N - 3) / 4 在题设下是整除。
-/

namespace OMA.S_mse_3163862_c2

def m (N k : ℤ) : ℤ :=
  ⌊(((4 * (k : ℚ) + 5) ^ 2 - 1) / (4 * (k : ℚ) + 5 + (N : ℚ)))⌋

def satisfies (N k : ℤ) : Prop :=
  let a := (N - 3) / 4 - 3 * (k + 1) + m N k
  let b := 16 * k ^ 2 + (40 - 4 * m N k) * k - m N k * (N + 5) + 24
  let c := 5 * k - m N k
  let u : ℚ := (c : ℚ) ^ 2 + 4 * (k : ℚ) * (N : ℚ) -
    ((N : ℚ) ^ 2 - 30 * (N : ℚ) + 609) / 16
  let v : ℚ := 10 * (k : ℚ) - 2 * (m N k : ℚ) + ((N : ℚ) + 25) / 2
  1 ≤ k ∧ k ≤ (N - 3) / 4 ∧ v ≠ 0 ∧
    (a + 1) ^ 2 = 2 * (N + 1) - 4 * k - b ∧ c = ⌈u / v⌉

theorem main :
    ∀ B : ℕ, ∃ N : ℤ, (B : ℤ) < N ∧ N % 4 = 3 ∧ 1 ≤ (N - 3) / 4 ∧
      ¬ ∃ k : ℤ, satisfies N k := by sorry

end OMA.S_mse_3163862_c2
