-- corrects: oeis-a160474
import Mathlib

/-!
A160474（Johannes W. Meijer，https://oeis.org/A160474）的系数关系。
取 X = z²，r = n - 1。将 ZS1 第一列延伸至负奇数指标后，
X^(-j-1) 的系数为 2 ζ(-2j-1)。乘以中心阶乘多项式时，这些负次项
对 X^(m-1) 的贡献恰来自多项式的 X^(m+j) 项。去掉 GH 第一列
的非负次部分所产生的乘积，余下的贡献乘以 p(n) 即为 ZETA。
每个系数只涉及有限和，无需假设双向级数收敛。
-/

namespace OMA.S_oeis_a160474_c2

open Polynomial
noncomputable section

def central (r : ℕ) : ℚ[X] :=
  ∏ k ∈ Finset.range r, (X - C (((k + 1 : ℕ) : ℚ) ^ 2))

def negativeOdd (j : ℕ) : ℚ :=
  -_root_.bernoulli (2 * (j + 1)) / (j + 1 : ℚ)

/-- A160478 的 Maple 算法中 Zc(r)，已合并 2 的幂。 -/
def constantInput (r : ℕ) : ℚ :=
  (2 : ℚ) ^ (2 * r - 1) *
    (∑ j ∈ Finset.range r, (central (r - 1)).coeff j * negativeOdd j) /
    (((2 * r - 1).factorial : ℚ) * (2 * r + 1) * r)

def rationalLcm (x y : ℚ) : ℚ :=
  ((x.num.natAbs * y.den).lcm (y.num.natAbs * x.den) : ℚ) / (x.den * y.den : ℚ)

/-- p(r+1)，按 A160478 的分母算法计算。 -/
def rowDenominator : ℕ → ℚ
  | 0 => 1
  | 1 => (constantInput 1).den
  | r + 2 => rationalLcm
      (rowDenominator (r + 1) * (((r : ℚ) + 2) * (2 * r + 5) / 2))
      (constantInput (r + 2)).den

def scale (r : ℕ) : ℚ :=
  rowDenominator r * 4 ^ r / (2 * r + 1).factorial

def correction (r m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (r + 1), (central r).coeff (m + j) * negativeOdd j

def zeta (n m : ℕ) : ℚ :=
  scale (n - 1) * correction (n - 1) m

/-- A160476 是右边列绝对值，A160479 是其相邻项之比。 -/
def edge (n : ℕ) : ℚ := |zeta n (n - 1)|

def zl (n : ℕ) : ℚ := edge n / edge (n - 1)

theorem main :
    (∀ n : ℕ, 2 ≤ n → zeta n n = 0 ∧
      zeta n (n - 1) = -(rowDenominator (n - 1) * 4 ^ (n - 1) /
        (6 * ((2 * n - 1).factorial : ℚ)))) ∧
    (∀ n m : ℕ, 3 ≤ n → 2 ≤ m →
      zeta n m = zl n *
        (zeta (n - 1) (m - 1) - ((n - 1 : ℕ) : ℚ) ^ 2 * zeta (n - 1) m)) := by
  sorry

end
end OMA.S_oeis_a160474_c2
