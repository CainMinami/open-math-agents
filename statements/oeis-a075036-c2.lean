-- corrects: oeis-a075036
import Mathlib

/-!
# A075036 与 A215199 的最小相邻数对

来源 https://oeis.org/A075036 （Chai Wah Wu，2019-03-12，FORMULA）
及 https://oeis.org/A215199 。

原条目关于所有下标的最高赋值的评论与其数据冲突，且没有给出修正条件。
这里处理条目明确提出的素数下标猜想及其一般上界。用 IsLeast 表示数列项，
使素数下标的等式同时断言两边的最小值在相同的下标处有定义，不给空集指定数值。
-/

namespace OMA.S_oeis_a075036_c2

/-- A075036 在下标 n 处的全部候选值。 -/
def pairs (n : ℕ) : Set ℕ :=
  {k | k.divisors.card = 2 * n ∧ (k + 1).divisors.card = 2 * n}

/-- 一个素数乘以另一个不同素数的 e 次幂。 -/
def form (e m : ℕ) : Prop :=
  ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ m = r * s ^ e

/-- A215199 在下标 e 处的全部候选值。 -/
def special (e : ℕ) : Set ℕ := {k | form e k ∧ form e (k + 1)}

theorem main :
    (∀ n b : ℕ, 1 < n → IsLeast (special (n - 1)) b →
      ∃ a, IsLeast (pairs n) a ∧ a ≤ b) ∧
    (∀ p k : ℕ, p.Prime → (IsLeast (pairs p) k ↔ IsLeast (special (p - 1)) k)) := by
  sorry

end OMA.S_oeis_a075036_c2
