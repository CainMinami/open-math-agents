-- corrects: mse-3754342
import Mathlib

/-!
原题 https://math.stackexchange.com/questions/3754342 的分母迭代猜想。
要求初始商不是整数。按例子 3/4 = 0.750…，有限小数末尾补零。
每一步取当前商的第 n 位小数，加到分母的第 n 位。
-/

namespace OMA.S_mse_3754342_c2

noncomputable def decimalDigit (x : ℝ) (n : ℕ) : ℤ :=
  ⌊x * (10 : ℝ) ^ n⌋ % 10

noncomputable def denominator (a b : ℕ) : ℕ → ℝ
  | 0 => b
  | n + 1 => denominator a b n +
      (decimalDigit ((a : ℝ) / denominator a b n) (n + 1) : ℝ) / (10 : ℝ) ^ (n + 1)

noncomputable def quotient (a b n : ℕ) : ℝ := (a : ℝ) / denominator a b n

theorem main : ∀ a b : ℕ, 0 < a → 0 < b → ¬ b ∣ a →
    ∃ L : ℝ, Filter.Tendsto (quotient a b) Filter.atTop (nhds L) ∧ Irrational L := by
  sorry

end OMA.S_mse_3754342_c2
