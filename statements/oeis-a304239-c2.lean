-- corrects: oeis-a304239
import Mathlib

/-!
# A304239 的首次极值下标与 A304240 的带符号极值

来源为 M. F. Hasler 的 https://oeis.org/A304239 和 https://oeis.org/A304240 。
原条目没有提出开放猜想。这里形式化条目中 PARI 程序对整个数列的生成规则，
以及 A304239 的评论中给出的 A304240 与 A304239 的逐项关系。

扫描到任意 N 时，只有右端零点已经出现的区间才产生输出。M(0) = 0，
首段与其余各段按同一规则处理。两张输出表的表头均对应 OEIS 的第 1 项。
-/

namespace OMA.S_oeis_a304239_c2

def mertens (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℤ)

/-- 相继两个零点之间有至少一个整数，且内部没有其他零点。 -/
def Gap (a b : ℕ) : Prop :=
  a + 1 < b ∧ mertens a = 0 ∧ mertens b = 0 ∧
    ∀ k : ℕ, a < k → k < b → mertens k ≠ 0

/-- 正区间取最大值，负区间取最小值。有并列时只取首次达到该值的下标。 -/
def FirstExtremum (a b i : ℕ) : Prop :=
  a < i ∧ i < b ∧
    ((∀ k : ℕ, a < k → k < b → 0 < mertens k ∧ mertens k ≤ mertens i) ∨
     (∀ k : ℕ, a < k → k < b → mertens k < 0 ∧ mertens i ≤ mertens k)) ∧
    ∀ k : ℕ, a < k → k < i → mertens k ≠ mertens i

/-- A304239 的扫描下标寄存器。复位后用下标 0 表示当前振幅为零。 -/
def bestIndex : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if mertens (n + 1) = 0 then 0
    else if |mertens (bestIndex n)| < |mertens (n + 1)| then n + 1 else bestIndex n

/-- A304239 的程序在遇到零点时输出上一段保留的下标。 -/
def indices : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    if mertens (n + 1) = 0 ∧ mertens (bestIndex n) ≠ 0 then
      indices n ++ [bestIndex n]
    else indices n

/-- A304240 的程序独立保存带符号的值，不记录下标。 -/
def bestValue : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    if mertens (n + 1) = 0 then 0
    else if |bestValue n| < |mertens (n + 1)| then mertens (n + 1) else bestValue n

def extrema : ℕ → List ℤ
  | 0 => []
  | n + 1 =>
    if mertens (n + 1) = 0 ∧ bestValue n ≠ 0 then
      extrema n ++ [bestValue n]
    else extrema n

/-- 每个非空区间有唯一的首次极值下标。对任意扫描长度，输出严格递增，
恰好列出全部已结束区间的这些下标，逐项取 Mertens 函数得到 A304240 的输出。 -/
theorem main :
    (∀ a b : ℕ, Gap a b → ∃! i : ℕ, FirstExtremum a b i) ∧
    ∀ N : ℕ, (indices N).Pairwise (· < ·) ∧
      (∀ i : ℕ, i ∈ indices N ↔
        ∃ a b : ℕ, b ≤ N ∧ Gap a b ∧ FirstExtremum a b i) ∧
      (indices N).map mertens = extrema N := by sorry

end OMA.S_oeis_a304239_c2
