-- corrects: mo-220105
import Mathlib

/-!
# 平均素因子的原像分布
原题 https://mathoverflow.net/questions/220105

采用原作者认可的 Lucia 的解释。对每个横坐标，图中纵坐标可按素因子
个数分层。各层贡献等于相应整数区间的长度乘以区间内该类整数的实际比例。
从 57 起，四个及更多素因子的贡献为零。三因子层在 216 消失，
二因子层在 3163 消失，最后一个非空区间各自被上限截短。
线性和二次描述的是区间长度，局部比例会波动，图中点无需精确共线。
-/

namespace OMA.S_mo_220105_c2

open Finset

/-- 按重数计素因子。Nat.nthRoot 取整数下整根。 -/
def meanPrimeFactor (n : ℕ) : ℕ :=
  Nat.nthRoot (ArithmeticFunction.cardFactors n) n

def fiber (k : ℕ) : Finset ℕ :=
  (Icc 2 (10^7)).filter fun n => meanPrimeFactor n = k

def window (k d : ℕ) : Finset ℕ :=
  Ico (k^d) (min ((k+1)^d) (10^7+1))

def layer (k d : ℕ) : Finset ℕ :=
  (window k d).filter fun n => ArithmeticFunction.cardFactors n = d

/-- 空区间的比例按有理数除法约定为零。 -/
def density (k d : ℕ) : ℚ :=
  ((layer k d).card : ℚ) / (window k d).card

def squareWidth (k : ℕ) : ℕ :=
  if k < 3162 then 2*k+1 else if k = 3162 then 1757 else 0

def cubeWidth (k : ℕ) : ℕ :=
  if k < 215 then 3*k^2+3*k+1 else if k = 215 then 61626 else 0

theorem main : ∀ k : ℕ, 57 ≤ k → k ≤ 10^7 →
    (window k 2).card = squareWidth k ∧
    (window k 3).card = cubeWidth k ∧
    (fiber k).card = (if k.Prime then 1 else 0) + (layer k 2).card + (layer k 3).card ∧
    ((fiber k).card : ℚ) = (if k.Prime then 1 else 0) +
      squareWidth k * density k 2 + cubeWidth k * density k 3 := by
  sorry

end OMA.S_mo_220105_c2
