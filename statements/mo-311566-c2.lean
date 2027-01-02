-- corrects: mo-311566
import Mathlib

/-!
MathOverflow 311566 原帖询问下述 Schur 函数恒等式的文献出处。
直接出处为 N. Bonneux, Z. Hamaker, J. Stembridge, M. Stevens,
*Wronskian Appell Polynomials and Symmetric Functions*, Theorem 6.1, (6.2).
https://websites.umich.edu/~jrs/papers/appell.pdf#page=12
https://mathoverflow.net/questions/311566

在有理对称函数环 Λℚ = ℚ[p₁,p₂,…] 中工作，变量 0 不使用。
分拆以补零至 d 行的弱递减非负整数列表示，行号从 0 开始。
-/

namespace OMA.S_mo_311566_c2

open Finset
noncomputable section

abbrev Sym := MvPolynomial ℕ ℚ

/-- 幂和基的自由生成元，使用正下标。 -/
def p (k : ℕ) : Sym := MvPolynomial.X k

/-- 由生成函数 exp(∑ pₖ zᵏ/k) 的系数递推定义完全齐次对称函数。 -/
def complete : ℕ → Sym
  | 0 => 1
  | m + 1 => MvPolynomial.C ((↑(m + 1) : ℚ)⁻¹) *
      ∑ k ∈ Icc 1 (m + 1), if 0 < k then p k * complete (m + 1 - k) else 0
termination_by m => m
decreasing_by omega

def h (m : ℤ) : Sym := if 0 ≤ m then complete m.toNat else 0

variable {d : ℕ}

def stair (i : Fin d) : ℤ := (d : ℤ) - 1 - i.val

/-- 转置的 Jacobi–Trudi 矩阵，b 为分拆的 β 数。 -/
def jt (b : Fin d → ℤ) : Matrix (Fin d) (Fin d) Sym :=
  Matrix.of fun i j => h (b j - stair i)

def schur (l : Fin d → ℤ) : Sym := (jt (l + stair)).det

/-- 从第 i 行起移去 k 格边条，若在第 j 行结束，则该行应剩下的格数。
这是将各行移除的格数相加、消去中间行长后得到的值。 -/
def remaining (l : Fin d → ℤ) (i : Fin d) (k : ℕ) (j : Fin d) : ℤ :=
  l i - (k : ℤ) + j.val - i.val

/-- 末行是仍需移去至少一格的最后一行。k 为正时，起始行总满足此条件。 -/
def lastRow (l : Fin d → ℤ) (i : Fin d) (k : ℕ) : Fin d :=
  (insert i (univ.filter fun r => remaining l i k r < l r)).max' (by simp)

/-- 按起始行枚举大小为 k 的可移除边条。末行必须移去至少一格，
且剩余格数非负并不少于下方任一行的长度，从而保持分拆形状。 -/
def rimHooks (l : Fin d → ℤ) (k : ℕ) : Finset (Fin d) :=
  univ.filter fun i =>
    let j := lastRow l i k
    let m := remaining l i k j
    0 ≤ m ∧ m < l j ∧ ∀ r, j < r → l r ≤ m

/-- 去掉边条得到 μ。相邻两行被移去的格子必须恰好重叠一列，
这等价于连通且不含 2×2 方块，故 μᵣ = λᵣ₊₁ - 1 (i ≤ r < j)。
末行长度由总大小 k 决定，边条高度为 j-i。 -/
def removeHook (l : Fin d → ℤ) (i : Fin d) (k : ℕ) (r : Fin d) : ℤ :=
  let j := lastRow l i k
  if r = j then remaining l i k j
  else if hr : i ≤ r ∧ r < j then l ⟨r.val + 1, by omega⟩ - 1 else l r

/-- 任意 λ ⊢ n 的 Schur 函数广义 Newton 恒等式，见上述 Theorem 6.1。 -/
theorem main : ∀ (d n : ℕ) (l : Fin d → ℤ),
    Antitone l → (∀ i, 0 ≤ l i) → (∑ i, l i) = (n : ℤ) →
    (n : Sym) * schur l =
      ∑ k ∈ Icc 1 n, p k * ∑ i ∈ rimHooks l k,
        (-1 : Sym) ^ ((lastRow l i k).val - i.val) * schur (removeHook l i k) := by
  sorry

end
end OMA.S_mo_311566_c2
