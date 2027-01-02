-- corrects: mo-334047
import Mathlib

/-!
# 单位圆上几何级数节点的 Vandermonde 矩阵的奇异值分布

原题 https://mathoverflow.net/questions/334047 询问大维数下观察到的两端聚集。
这里用 Baire 范畴解释一般性，角度以圈为单位，在改变维数时保持固定。
奇异值按重数计，误差为未归一化的绝对误差。

对典型的无理角和每个正整数 k，存在任意大的 N = kq，使 q 个奇异值
在 √(kN) 附近，其余全在零附近，误差可以任意小。k = 2 时两端各半，
而同一角度取 k = 1 又有全谱靠近 √N 的子序列。因此两端均有正比例
奇异值的现象可以反复出现，却不能作为对所有充分大维数的结论。
-/

namespace OMA.S_mo_334047_c2

noncomputable def node (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

noncomputable def vand (z : ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => z ^ (i.val * j.val)

noncomputable def singular (z : ℂ) (n : ℕ) (i : Fin n) : ℝ :=
  Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self (vand z n)).eigenvalues i)

def clustered (z : ℂ) (k q : ℕ) (ε : ℝ) : Prop :=
  ∃ s : Finset (Fin (k * q)), s.card = q ∧
    (∀ i ∈ s, |singular z (k * q) i - Real.sqrt ((k : ℝ) * (↑(k * q) : ℝ))| < ε) ∧
    (∀ i ∉ s, singular z (k * q) i < ε)

theorem main : ∀ᶠ t in residual ℝ, Irrational t ∧ ‖node t‖ = 1 ∧
    ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ q > m, clustered (node t) k q ε := by sorry

end OMA.S_mo_334047_c2
