-- corrects: oeis-a121669
import Mathlib

/-!
# A121669 在 10^n 以内的项数

https://oeis.org/A121669 的 2022 年猜想所列增长公式有误。这里求出
计数的渐近主项和精确系数。固定连续数字 19 后，剩余数位和为 9。
因此当 n ≥ 3 时，暂不考虑整除条件的计数为 (n−1) * choose (n+6) 9。

从个位起以 0 编号。用 p 记录串 19 中数字 9 的位置，再按非降序记录
其余 9 个单位所在的位置 x i。相应的数为 19 * 10^p + ∑ i, 10^(x i)。
这些单位避开 p 和 p+1，且任一位置至多出现 9 次，故不会产生进位。
反之，任一符合条件的数都唯一确定这种编码。两个串 19 无法重叠，
若同时出现则数位和至少为 20。补前导零不影响条件，端点 10^n 的数位和为 1。
-/

namespace OMA.S_oeis_a121669_c2

abbrev Term (n : ℕ) :=
  {w : Fin (n - 1) × (Fin 9 → Fin n) //
    Monotone w.2 ∧
    (∀ i, (w.2 i).val ≠ w.1.val ∧ (w.2 i).val ≠ w.1.val + 1) ∧
    (19 * 10 ^ w.1.val + ∑ i, 10 ^ (w.2 i).val : ZMod 19) = 0}

noncomputable def count (n : ℕ) := Nat.card (Term n)

/- 满足其余条件的数中，能被 19 整除的比例趋于 (1 − 18⁻⁸)/19。 -/
open Filter Topology in
theorem main :
    Tendsto (fun n : ℕ => (count n : ℝ) / (n : ℝ)^10) atTop
      (𝓝 ((1 - 1 / (18 : ℝ)^8) / (19 * Nat.factorial 9))) := by sorry

end OMA.S_oeis_a121669_c2
