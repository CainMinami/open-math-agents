-- corrects: mo-201419
import Mathlib

/-!
MathOverflow 201419  https://mathoverflow.net/questions/201419

原帖询问所列问题中是否已有部分解答。这里回答 Bhargava 的第 33 问，证明
任意无限整数集 S 的广义指数级数在整个复平面绝对收敛，且它在 1 处的实值
是无理数。后一结论见 A. Mingarelli 的工作及 J.-L. Chabert 的综述
An overview of some recent developments on integer-valued polynomials, Proposition 5.1.

采用 M. Bhargava, The Factorial Function and Generalizations (2000), Theorem 9
及其证明中的等价刻画。每个 n 次首一整系数多项式在 S 上的固定除数都整除
n!_S，且原文公式 (6) 的首一多项式达到 n!_S。因此这些固定除数的最小公倍数
正是由各素数的 p-ordering 定义的 Bhargava 阶乘。
-/

namespace OMA.S_mo_201419_c2

open Polynomial

/-- 所有 n 次首一整系数多项式在 S 上的固定除数的正公倍数。 -/
def commonMultiples (S : Set ℤ) (n : ℕ) : Set ℕ :=
  {b | 0 < b ∧ ∀ (f : ℤ[X]), f.Monic → f.natDegree = n →
    ∀ d : ℕ, (∀ x ∈ S, (d : ℤ) ∣ f.eval x) → d ∣ b}

/-- Bhargava 广义阶乘 n!_S，取固定除数的最小公倍数。 -/
noncomputable def bhargava (S : Set ℤ) (n : ℕ) : ℕ :=
  sInf (commonMultiples S n)

theorem main : ∀ S : Set ℤ, S.Infinite →
    (∀ z : ℂ, Summable (fun n : ℕ => ‖z ^ n / (bhargava S n : ℂ)‖)) ∧
    Irrational (∑' n : ℕ, (1 : ℝ) / bhargava S n) := by sorry

end OMA.S_mo_201419_c2
