-- corrects: oeis-a002285
import Mathlib

/-!
# OEIS A002285 与调和数的位数

https://oeis.org/A002285 中 Weisstein 的猜想涉及 A114467、A114468
的十进制位数，以及 A001008、A002805 在任意整数底 k ≥ 2 下的对数整部。
保留原式分母 k^(n-1) 时，小数点右移一位，极限应为 k * log_k(e)。
等价地，若以 k^n 归一化，则极限为 log_k(e)。
-/

namespace OMA.S_oeis_a002285_c2

open Filter Topology

/-- 第 m 个调和数，分子、分母由 ℚ 的既约表示给出。 -/
def H (m : ℕ) : ℚ := ∑ i ∈ Finset.Icc 1 m, (1 : ℚ) / i

theorem main :
    Tendsto (fun n : ℕ => ((Nat.digits 10 (H (10 ^ n)).num.natAbs).length : ℝ) / 10 ^ ((n : ℝ) - 1))
      atTop (𝓝 (10 * Real.logb 10 (Real.exp 1))) ∧
    Tendsto (fun n : ℕ => ((Nat.digits 10 (H (10 ^ n)).den).length : ℝ) / 10 ^ ((n : ℝ) - 1))
      atTop (𝓝 (10 * Real.logb 10 (Real.exp 1))) ∧
    ∀ k : ℕ, 2 ≤ k →
      Tendsto (fun n : ℕ => (Nat.log k (H (k ^ n)).num.natAbs : ℝ) / (k : ℝ) ^ ((n : ℝ) - 1))
        atTop (𝓝 ((k : ℝ) * Real.logb k (Real.exp 1))) ∧
      Tendsto (fun n : ℕ => (Nat.log k (H (k ^ n)).den : ℝ) / (k : ℝ) ^ ((n : ℝ) - 1))
        atTop (𝓝 ((k : ℝ) * Real.logb k (Real.exp 1))) := by
  sorry

end OMA.S_oeis_a002285_c2
