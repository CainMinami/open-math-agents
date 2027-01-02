-- corrects: mo-392985
import Mathlib

/-!
# 相邻素数的严格下降次数

原题 https://mathoverflow.net/questions/392985/sum-involving-consecutive-prime-numbers

对每个固定素数 q，先给出含 π(x) 的估计，再给出只含 x 和 q 的上下界。
两界之比为 O_q(log log x)，由此确定 T(x,q) = x / (log x)^(1+o(1))
中的对数指数。这里未断言更精细的主项常数。

素数从下标 0 开始，取 i < π(⌊x⌋) 时仍计入从最后一个不超过 x 的素数
到下一个素数的间隔。对正分母 q^m，分数的小数部分等于余数除以 q^m，
所以可以直接严格比较余数。每个间隔中 q^m 超过右端点后所有项都为零。
-/

namespace OMA.S_mo_392985_c2

open Filter
open scoped Topology

noncomputable def shiftedPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime i - 1

noncomputable def gapDescents (q a b : ℕ) : ℕ :=
  ∑' m : ℕ, if 0 < m ∧ b % (q ^ m) < a % (q ^ m) then 1 else 0

noncomputable def totalDescents (x : ℝ) (q : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (Nat.primeCounting ⌊x⌋₊),
    gapDescents q (shiftedPrime i) (shiftedPrime (i + 1))

/-- 固定素数 q 时的显式双边估计及对数渐近式。 -/
theorem main :
    ∀ q : ℕ, q.Prime →
      (∀ᶠ x : ℝ in atTop,
        (Nat.primeCounting ⌊x⌋₊ : ℝ) / (q - 1 : ℝ) -
          (Real.log x / Real.log q + 2) ≤ (totalDescents x q : ℝ) ∧
        (totalDescents x q : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) *
          (1 + (Real.log (Real.log x) + Real.log 4) / Real.log q) ∧
        x / (4 * (q - 1 : ℝ) * Real.log x) ≤ (totalDescents x q : ℝ) ∧
        (totalDescents x q : ℝ) ≤ 12 * Real.log (Real.log x) * x / Real.log x) ∧
      Tendsto (fun x : ℝ => Real.log (x / (totalDescents x q : ℝ)) /
        Real.log (Real.log x)) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_392985_c2
