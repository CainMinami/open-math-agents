-- corrects: mo-262980
import Mathlib

/-!
# 布尔立方体上线性阈值函数的精确一致逼近

https://mathoverflow.net/questions/262980

每个布尔向量唯一编码一个符号向量。对任意实权重和偏置，给出关于维数
和容许错误比例的显式次数上界。固定正误差时，上界为 O(√n)。
-/

namespace OMA.S_mo_262980_c2

def vertex {n : ℕ} (x : Fin n → Bool) (i : Fin n) : ℝ :=
  if x i then 1 else -1

noncomputable def threshold {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (x : Fin n → Bool) : ℝ :=
  if 0 ≤ (∑ i, a i * vertex x i) + b then 1 else 0

noncomputable def degreeBound (n : ℕ) (ε : ℝ) : ℕ :=
  let t := max 1 (6 / ε)
  ⌈t ^ 2⌉₊ + 2 * ⌈(t ^ 2 + 1) * (t * Real.sqrt (n + 1))⌉₊

theorem main : ∀ (n : ℕ) (a : Fin n → ℝ) (b ε : ℝ), 0 < ε →
    ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ degreeBound n ε ∧
      (1 - ε) * (2 : ℝ) ^ n ≤
        ((Finset.univ.filter fun x : Fin n → Bool =>
          MvPolynomial.eval (vertex x) p = threshold a b x).card : ℝ) := by sorry

end OMA.S_mo_262980_c2
