-- corrects: oeis-a143700
import Mathlib

/-!
# OEIS A143700 的两种极小刻画与 abc 不等式

来源 https://oeis.org/A143700 ，Artur Jasinski 与 M. F. Hasler。
原条目的标题在全部正奇数拆分中最小化 rad(m(2^n-m))，首条注释则在
m ≤ 2^n-m 时最小化 rad(2^n m(2^n-m))。两处都要求并列时取最小的 m。

下方按条目程序的半区间搜索思路，用两个因子的根基之积比较候选数。
对每个 n ≥ 1，证明搜索结果同时满足上述两种刻画，并将条目提到的
abc 联系表述为同一常数、同一指数下的等价条件，范围限于 c = 2^n。
条目没有提出独立的猜想，此处也不假设或断言 abc 猜想成立。
-/

namespace OMA.S_oeis_a143700_c2

/-- A007947，所有不同素因子的乘积。 -/
def rad (m : ℕ) : ℕ := m.primeFactors.prod id

/-- 依次比较 1, 3, …, 2j+1，只在分数严格减小时更新。 -/
def scan (score : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 =>
    let b := scan score j
    let m := 2 * (j + 1) + 1
    if score m < score b then m else b

/-- 取到满足 2(2j+1) ≤ 2^n 的最后一个奇数为止。序列从 n = 1 开始。 -/
def a (n : ℕ) : ℕ :=
  scan (fun m => rad m * rad (2 ^ n - m)) ((2 ^ n - 2) / 4)

/-- m 在指定范围内使 f 最小，且不大于其他任何达到该值的候选数。 -/
def FirstMin (P : ℕ → Prop) (f : ℕ → ℕ) (m : ℕ) : Prop :=
  P m ∧ ∀ k, P k → f m ≤ f k ∧ (f m = f k → m ≤ k)

theorem main : ∀ n : ℕ, 0 < n →
    FirstMin (fun m => 0 < m ∧ m < 2 ^ n ∧ Odd m)
      (fun m => rad (m * (2 ^ n - m))) (a n) ∧
    FirstMin (fun m => Odd m ∧ m ≤ 2 ^ n - m ∧ 2 ^ n - m < 2 ^ n)
      (fun m => rad (2 ^ n * (m * (2 ^ n - m)))) (a n) ∧
    ∀ ε K : ℝ, 0 < ε → 0 < K →
      ((∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y → x + y = 2 ^ n →
          (2 : ℝ) ^ n ≤ K * (rad (2 ^ n * (x * y)) : ℝ) ^ (1 + ε)) ↔
        (2 : ℝ) ^ n ≤ K * (2 * (rad (a n * (2 ^ n - a n)) : ℝ)) ^ (1 + ε)) := by
  sorry

end OMA.S_oeis_a143700_c2
