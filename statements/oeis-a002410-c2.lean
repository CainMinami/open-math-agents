-- corrects: oeis-a002410
import Mathlib

namespace OMA.S_oeis_a002410_c2

open Filter

/-!
OEIS A002410 与 A374074，序号均从 1 开始。

A002410 的 “close to” 未给出容差。这里把 ±(...) 明确为加性误差 o(n)，
即对每个 ε > 0，充分大时绝对误差至多 ε n。A374074 提议的 √n/2 与
n/(π log(n+1)) 都是这个量级内的修正。此处讨论渐近精度，不涉及有限样本的拟合。
-/

def OddComposite (m : ℕ) : Prop := Odd m ∧ 1 < m ∧ ¬ m.Prime

noncomputable def weight (m : ℕ) : ℝ :=
  (m : ℝ) / 2 ^ m.primeFactorsList.length

/-- A374074 按权值递增排列奇合数。原表的排序键为此权值的两倍。
奇数分子保证不同的 m 不会有相同权值。 -/
def IsA374074 (n m : ℕ) : Prop :=
  OddComposite m ∧
    {k : ℕ | OddComposite k ∧ weight k < weight m}.encard + 1 = n

def PositiveZero (z : ℂ) : Prop :=
  riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 0 < z.im

/-- 重数为 d 的零点贡献 d 个副本，编号 0 到 d - 1。 -/
def ZeroCopy (p : ℂ × ℕ) : Prop :=
  PositiveZero p.1 ∧ p.2 < analyticOrderNatAt riemannZeta p.1

/-- 严格低于该高度的副本不足 n 个，计入该高度后至少有 n 个。
这也处理同一高度有多个零点的情形。 -/
def IsA002410 (n : ℕ) (a : ℤ) : Prop :=
  ∃ z : ℂ, PositiveZero z ∧
    {p : ℂ × ℕ | ZeroCopy p ∧ p.1.im < z.im}.encard < n ∧
    (n : ℕ∞) ≤ {p : ℂ × ℕ | ZeroCopy p ∧ p.1.im ≤ z.im}.encard ∧
    a = round z.im

noncomputable def prediction (n m : ℕ) : ℝ :=
  2 * Real.pi * weight m - (n : ℝ) / 2

theorem main :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ (m : ℕ) (a : ℤ), IsA374074 n m ∧ IsA002410 n a ∧
        |(a : ℝ) - prediction n m| ≤ ε * n := by sorry

end OMA.S_oeis_a002410_c2
