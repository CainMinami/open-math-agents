-- corrects: oeis-a281900
import Mathlib

/-!
# A281900 与 A281579

来源 https://oeis.org/A281900 与 https://oeis.org/A281579
原形式化由 @prbuckley 编写。本版要求每个右极大等差段至少有两项，
从而公差由前两项确定，下一段从本段末项开始且起点严格前移。
按零起点编号，序列第 n 项给出第 n 段的项数。猜想断言在满足这些条件的
字典序最小序列中，每个不小于 2 的整数都出现。
-/

namespace OMA.S_oeis_a281900_c2

/-- Starting index of the `n`-th run in `a`, 0-based. -/
def runStart (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => runStart a n + a n - 1

/-- The values of `a` on `[start, start + len)` form a right-maximal arithmetic
progression. -/
def IsRightMaximalAP (a : ℕ → ℕ) (start len : ℕ) : Prop :=
  2 ≤ len ∧
    ∃ d : ℤ,
      (∀ i < len, (a (start + i) : ℤ) = a start + d * i) ∧
      (a (start + len) : ℤ) ≠ a start + d * len

/-- `a` has the self-describing overlapping-run property of A281579 (0-based). -/
def HasRunProperty (a : ℕ → ℕ) : Prop :=
  (∀ n, 0 < a n) ∧ ∀ n, IsRightMaximalAP a (runStart a n) (a n)

/-- Lexicographically earliest positive sequence with `HasRunProperty`. -/
def IsA281579 (a : ℕ → ℕ) : Prop :=
  HasRunProperty a ∧
    ∀ b : ℕ → ℕ, HasRunProperty b →
      b = a ∨ ∃ k, a k < b k ∧ ∀ i < k, a i = b i

/-- Every integer `k ≥ 2` appears in A281579. -/
theorem main :
    ∃ a : ℕ → ℕ, IsA281579 a ∧ ∀ k, 2 ≤ k → ∃ i, a i = k := by
  sorry

end OMA.S_oeis_a281900_c2
