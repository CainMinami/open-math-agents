-- corrects: mo-396240
import Mathlib

/-!
MathOverflow 396240, https://mathoverflow.net/questions/396240

用前缀和表示下三角全一矩阵的作用。给定上一前缀和 s，下一前缀和 t 的
核是 exp (-(t-s)²/2)。将核的 Taylor 多项式按 t 和 s 展开后，逆序逐维
求积。每步只保留一个次数至多 2m 的多项式。用稠密系数并预先计算幂、
阶乘和二项式系数，每步 O(m²) 项各需至多 O(m) 次实数算术运算。
同一维数和半径内的多组上下界可以共用截断阶数与核系数。
误差保证针对未归一化的积分，采用精确实数算术。
-/

namespace OMA.S_mo_396240_c2

open Polynomial Finset
noncomputable section

/-- (Lx)ᵢ，其中 Lᵢⱼ 在 j ≤ i 时为 1，其余为 0。 -/
def prefixSum {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, if j ≤ i then x j else 0

/-- 逐项求积，反向区间为空集。 -/
def mass (a b : ℝ) (p : ℝ[X]) : ℝ :=
  if a ≤ b then
    ∑ i ∈ range (p.natDegree + 1),
      p.coeff i * ((b ^ (i + 1) - a ^ (i + 1)) / (i + 1 : ℝ))
  else 0

/-- 第 k 个 Taylor 项中的二项展开。 -/
def transfer (m : ℕ) (a b : ℝ) (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ range m, C ((-(1 / 2 : ℝ)) ^ k / (k.factorial : ℝ)) *
    ∑ j ∈ range (2 * k + 1),
      C (mass a b (X ^ j * p) * ((2 * k).choose j : ℝ)) * (-X) ^ (2 * k - j)

/-- 从末坐标开始，每次用上一步的系数表计算新的系数表。 -/
def sweep (m : ℕ) : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ[X]
  | 0, _, _ => 1
  | n + 1, l, u => transfer m (l 0) (u 0) (sweep m n (l ∘ Fin.succ) (u ∘ Fin.succ))

/-- 只依赖维数和坐标界的统一截断阶数。 -/
def terms (n : ℕ) (R : ℝ) : ℕ :=
  ⌊(4 * R ^ 2 + Real.log (1000 * (n + 1 : ℝ) * (1 + 4 * R) ^ n)) / Real.log 2⌋₊ + 1

theorem main : ∀ (n : ℕ) (R : ℝ), 0 ≤ R →
    ∀ (l u : Fin n → ℝ), (∀ i, |l i| ≤ R) → (∀ i, |u i| ≤ R) →
    let m := terms n R
    (sweep m n l u).natDegree ≤ 2 * m ∧
    |(∫ x : Fin n → ℝ in {x | ∀ i, l i ≤ prefixSum x i ∧ prefixSum x i ≤ u i},
        Real.exp (-(1 / 2 : ℝ) * ∑ i, x i ^ 2)) -
      (sweep m n l u).eval 0| < 1 / 1000 := by sorry

end
end OMA.S_mo_396240_c2
