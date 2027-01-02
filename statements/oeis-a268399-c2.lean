-- corrects: oeis-a268399
import Mathlib

/-!
OEIS A268399  https://oeis.org/A268399
Mathar 的两条递推，含从序列起点 5 开始的精确适用范围。
边界参考 https://isitsolved.com/journal/2611.00226 。

按 Pan 的生成函数定义序列。令 f = √(1-4x)，则
2x² A(x) = 1 - 4x + x² - x⁴ + 10x⁵ + (-1 + 2x + x² + 2x³ + 5x⁴) f。
s k 是 f 的二项式系数 (-4)^k binom(1/2,k)，以下用相邻项比值计算。
n ≥ 4 时多项式部分对 x^(n+2) 无贡献，前三次及常数项按原序列补零。
-/

namespace OMA.S_oeis_a268399_c2

def s : ℕ → ℚ
  | 0 => 1
  | k + 1 => (4 * (k : ℚ) - 2) * s k / (k + 1 : ℚ)

def a (n : ℕ) : ℚ :=
  if n < 4 then 0 else
  (-s (n + 2) + 2 * s (n + 1) + s n + 2 * s (n - 1) + 5 * s (n - 2)) / 2

def third (n : ℕ) : ℚ :=
  let x : ℚ := n;
  -(x+2)*(641*x-5292)*a n + (-641*x^2-1681*x+22692)*a (n-1)
    + (-4067*x^2+10502*x+80184)*a (n-2) + 6*(5629*x-11668)*(2*x-11)*a (n-3)

def second (n : ℕ) : ℚ :=
  let x : ℚ := n;
  (x+2)*(1023*x^2-11311*x+23730)*a n + (1023*x^3+15038*x^2-85751*x+44490)*a (n-1)
    - 10*(2*x-9)*(1023*x^2-2563*x+1450)*a (n-2)

theorem main : ∀ n : ℕ, 5 ≤ n →
    (third n = 0 ↔ 7 ≤ n) ∧ (second n = 0 ↔ 6 ≤ n) := by sorry

end OMA.S_oeis_a268399_c2
