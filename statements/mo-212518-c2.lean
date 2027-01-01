-- corrects: mo-212518
import Mathlib

/-!
# 二元生成函数的系数渐近
原题 https://mathoverflow.net/questions/212518

G(x,y) = (1 + (y²-y)x) / (1 - (y+1)x + (y-y³)x²)。
令 P n 为 xⁿ 的系数多项式，X 表示 y。清除分母即得下述初值和递推。
从状态 0 出发，边 00, 01, 10, 11 的权重分别为 1, y², y, y。
按状态切换次数分组得到一重二项式和。大于 √k 的阶乘用 Stirling 主项
代替，保留小阶乘以使估计一直适用到支撑边界。最后一个极限是原帖
作者 Nikola Kovachki 给出的中心方向公式。
-/
namespace OMA.S_mo_212518_c2
open Filter Polynomial
open scoped Topology
noncomputable section

/-- 上标为负或小于下标时取零。 -/
def binom (m : ℤ) (r : ℕ) : ℝ :=
  if 0 ≤ m then (m.toNat.choose r : ℝ) else 0

def cutFact (k m : ℕ) : ℝ :=
  if m ≤ k.sqrt then (m.factorial : ℝ)
  else Real.sqrt (2 * m) * (m / Real.exp 1) ^ m * Real.sqrt Real.pi

def approxBinom (k : ℕ) (m : ℤ) (r : ℕ) : ℝ :=
  if (r : ℤ) ≤ m then
    cutFact k m.toNat / (cutFact k r * cutFact k (m.toNat - r))
  else 0

/-- 在 k ≥ 2 时，两项分别对应奇数次和偶数次切换。 -/
def expansion (b : ℤ → ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (b ((n : ℤ) - k + 2*j + 1) j * b ((k : ℤ) - 2*j - 2) j +
     b ((n : ℤ) - k + 2*j + 2) (j+1) * b ((k : ℤ) - 2*j - 3) j)

def leading (n k : ℕ) : ℝ := expansion (approxBinom k) n k

theorem main :
    ∀ P : ℕ → Polynomial ℝ,
      P 0 = 1 → P 1 = 1 + X ^ 2 →
      (∀ n, P (n + 2) = (1 + X) * P (n + 1) + (X ^ 3 - X) * P n) →
      (∀ n k, 2 ≤ k → (P n).coeff k = expansion binom n k ∧
        (0 < (P n).coeff k ↔ 2*k ≤ 3*n + 1)) ∧
      Tendsto (fun p : ℕ × ℕ => (P p.1).coeff p.2 / leading p.1 p.2)
        ((atTop ×ˢ atTop) ⊓ 𝓟 {p : ℕ × ℕ | 2 ≤ p.2 ∧ 2*p.2 ≤ 3*p.1 + 1}) (𝓝 1) ∧
      Tendsto (fun n : ℕ => (P n).coeff n / (2^n / Real.sqrt (Real.pi * n)))
        atTop (𝓝 1) := by sorry

end
end OMA.S_mo_212518_c2
