-- corrects: mo-355412
import Mathlib

/-!
MathOverflow 355412  https://mathoverflow.net/questions/355412

将原帖的两个观察写成联合命题。第一个观察取渐近等价的通常含义，
第二个观察列出指定范围内全部解的序号、素数和余数和。
反驳第一个观察足以否定联合命题，并不否定第二个观察。
-/

namespace OMA.S_mo_355412_c2

open Filter Topology

/-- 从 1 开始编号的素数，使用时 n ≥ 2。 -/
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- 对所有严格小于 x 的素数取余并求和。 -/
def S (x : ℕ) : ℕ := ∑ q ∈ Nat.primesBelow x, x % q

theorem main :
    Tendsto (fun n : ℕ => (S (p n) : ℝ) / ((n : ℝ)^2 * Real.log (Real.log n)))
      atTop (𝓝 1) ∧
    (((Finset.Icc 2 78498).filter (fun n => p n ∣ S (p n))).image
      (fun n => (n, p n, S (p n))) =
      {(6, 13, 13), (39, 167, 1002), (333, 2239, 123145), (36931, 439867, 2789196647)}) := by
  sorry

end OMA.S_mo_355412_c2
