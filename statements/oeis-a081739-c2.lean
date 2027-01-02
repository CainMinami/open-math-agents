-- corrects: oeis-a081739
import Mathlib

/-!
# A081739 与 A076547 的整数序列关系

https://oeis.org/A081739 中 R. J. Mathar 的公式为 a(n) = A076547(n) - 1。
https://oeis.org/A076547 还明确提出其各项似乎总是整数。两条目的起始下标均为 1。
本修订将两项主张合在一起，问这两个精确的商是否对每个下标都给出相差 1 的整数。
只在有理数中比较两个商会得到恒等式，无法判定整数性。这里不使用截断除法。
-/

namespace OMA.S_oeis_a081739_c2

/-- A000367(2^n)，即偶下标 Bernoulli 数的既约分子。 -/
def N (n : ℕ) : ℤ := (bernoulli (2 ^ (n + 1))).num

/-- A081739 的定义式。 -/
def a (n : ℕ) : ℚ := (-1 / 2 ^ n) * ((N n : ℚ) + 1)

/-- A076547 的定义式。 -/
def b (n : ℕ) : ℚ := (2 ^ n - 1 - (N n : ℚ)) / 2 ^ n

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ x y : ℤ, a n = (x : ℚ) ∧ b n = (y : ℚ) ∧ x = y - 1 := by
  sorry

end OMA.S_oeis_a081739_c2
