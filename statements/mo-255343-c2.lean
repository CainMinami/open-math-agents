-- corrects: mo-255343
import Mathlib

/-!
# 双边复数列的整数性与离散绕数

原题 https://mathoverflow.net/questions/255343 要求用基础复分析证明整数性。
这里给出具体的绕数公式。用三角形窗的归一化自相关作 Laurent 多项式
的系数乘子，依次在 10N 次单位根上取值。将每个取样值乘以
前一个值的共轭，所得乘积的主值对数的虚部就是转角。证明当 N 充分大时，
这些乘积全部落在以 1 为中心、半径为 1/2 的开圆盘内，从而各取样点
和相邻点之间的线段均避开零，且总转角恰为级数和的 2π 倍。
-/

namespace OMA.S_mo_255343_c2

noncomputable section
open Complex
open scoped Real

def tent (N : ℕ) (k : ℤ) : ℝ := max (2 * (N : ℝ) - |(k : ℝ)|) 0

def weight (N : ℕ) (n : ℤ) : ℝ :=
  (∑ k ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N), tent N k * tent N (k + n)) /
  (∑ k ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N), tent N k ^ 2)

def sample (a : ℤ → ℂ) (N j : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(4 * (N : ℤ))) (4 * N),
    weight N n * a n * (exp (2 * π * I / (↑(10 * N : ℕ) : ℂ))) ^ (n * (j : ℤ))

def edge (a : ℤ → ℂ) (N j : ℕ) : ℂ :=
  sample a N (j + 1) * starRingEnd ℂ (sample a N j)

def turn (a : ℤ → ℂ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (10 * N), (log (edge a N j)).im

theorem main : ∀ a : ℤ → ℂ,
    Summable (fun n : ℤ => |(n : ℝ)| * ‖a n‖ ^ 2) →
    (∀ k : ℤ, HasSum (fun n : ℤ => a n * starRingEnd ℂ (a (n + k)))
      (if k = 0 then 1 else 0)) →
    ∃ m : ℤ, HasSum (fun n : ℤ => (n : ℝ) * ‖a n‖ ^ 2) (m : ℝ) ∧
      ∀ᶠ N : ℕ in Filter.atTop, (∀ j < 10 * N, ‖edge a N j - 1‖ < 1 / 2) ∧
        turn a N = 2 * π * (m : ℝ) := by
  sorry

end
end OMA.S_mo_255343_c2
