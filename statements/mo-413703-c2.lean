-- corrects: mo-413703
import Mathlib

/-!
# 平方差恒等式的推广

来源 https://mathoverflow.net/questions/413703

回答原帖第 3 问及其长度为 5 的第 2 问。用中心差分给出任意分拆的显式对称整数公式。
取 a 为最后一列就得到原帖的 Q。允许任意一列固定为正号，且无需预先排列分拆的各部分。
对总次数为 2^(n-1) 的单项式，其系数就是原帖的初等多重对称函数在 Heron 矩阵上的值。
这里给出统一的有限和，不主张第 1 问中各个特殊表达式与此和之间的变换恒等式。
-/

namespace OMA.S_mo_413703_c2

open Finset MvPolynomial

variable {n : ℕ}

/-- Heron 矩阵的全部行，true 表示正号。 -/
def rows (a : Fin n) : Finset (Fin n → Bool) :=
  univ.filter fun s => s a = true

/-- 原题的齐次多项式，在整数系数环中定义。 -/
noncomputable def Q (a : Fin n) : MvPolynomial (Fin n) ℤ :=
  ∏ s ∈ rows a, ∑ i, if s i then X i else -X i

/-- 分拆对应的单项式指数。 -/
noncomputable def twice (p : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => 2 * p i

/-- 取值网格的每个坐标从 0 到 2pᵢ。 -/
def grid (p : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i => range (2 * p i + 1)

/-- 中心差分的二项式权重。 -/
def weight (r j : ℕ) : ℤ :=
  (-1 : ℤ) ^ (2 * r - j) * (2 * r).choose j

/-- 仅用整数运算的分子，求和项中每个坐标均平移到以 0 为中心。 -/
def numerator (a : Fin n) (p : Fin n → ℕ) : ℤ :=
  ∑ k ∈ grid p, (∏ i, weight (p i) (k i)) *
    ∏ s ∈ rows a, ∑ i, if s i then (k i : ℤ) - p i else -((k i : ℤ) - p i)

def denominator (p : Fin n → ℕ) : ℤ :=
  ∏ i, (Nat.factorial (2 * p i) : ℤ)

/-- 显式整数公式。主定理的第一项保证整除。 -/
def formula (a : Fin n) (p : Fin n → ℕ) : ℤ :=
  numerator a p / denominator p

/-- 对所有 n ≥ 3 及 |p| = 2^(n-2)，给出 e_{2p}(K) 的值，且公式与各部分的次序
和固定正号列的选择无关。特别地，允许 p 恰有五个非零坐标。 -/
theorem main :
    ∀ (n : ℕ), 3 ≤ n → ∀ (a : Fin n) (p : Fin n → ℕ), (∑ i, p i) = 2 ^ (n - 2) →
      numerator a p = (Q a).coeff (twice p) * denominator p ∧
      (Q a).coeff (twice p) = formula a p ∧
      ∀ (b : Fin n) (σ : Equiv.Perm (Fin n)), formula b (p ∘ σ) = formula a p := by
  sorry

end OMA.S_mo_413703_c2
