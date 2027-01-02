-- corrects: oeis-a354753
import Mathlib

namespace OMA.S_oeis_a354753_c2

/-!
OEIS A354753（https://oeis.org/A354753）的项表从 1, 2, 2, 4, 4, 6, 2 开始，
第七项的示例也明确允许重复取 2。为区分原条目与评审提出的修订，
`unused = false` 表示原规则，`unused = true` 表示额外要求每一项都未出现过。
两个版本都要求相邻乘积不重复。
-/

/-- 已取到第 n 项时，第 n + 1 项的所有合法候选。 -/
def candidates (unused : Bool) (a : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {k | 0 < k ∧ 1 < Nat.gcd (a n) k ∧
    (unused = true → ∀ i, 1 ≤ i → i ≤ n → a i ≠ k) ∧
    ∀ i, 1 ≤ i → i < n → a i * a (i + 1) ≠ a n * k}

/-- 正整数下标从 1 开始。约定 a 0 = 0，仅用于唯一确定函数在区间外的值。 -/
def Follows (unused : Bool) (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 2 ∧
  ∀ n, 2 ≤ n → IsLeast (candidates unused a n) (a (n + 1))

/-- 两种规则各自唯一确定一个序列。恰好在要求项也不重复时，序列是正整数的排列。 -/
theorem main :
    ∀ unused : Bool, (∃! a, Follows unused a) ∧
      ∀ a, Follows unused a →
        (Set.BijOn a {i : ℕ | 0 < i} {k : ℕ | 0 < k} ↔ unused = true) := by sorry

end OMA.S_oeis_a354753_c2
