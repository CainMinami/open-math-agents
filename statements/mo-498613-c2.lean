-- corrects: mo-498613
import Mathlib

/-!
MathOverflow 498613, https://mathoverflow.net/questions/498613

将矩阵展平后，Z 是 ℓ_{1/2} 拟范数的平方根。稀疏重建也使用这种
非凸惩罚，参见 https://academic.oup.com/gji/article/207/2/811/2583648 §2.5.2。
概率列的贡献是 exp(H_{1/2}/2)，其中 Rényi 熵使用自然对数，
参见 https://mathworld.wolfram.com/RenyiEntropy.html 。

一般可逆矩阵按比例放大时，逆矩阵的 Z 按相反比例变化。
列随机约束下，唯一最大点是均匀矩阵。维数至少为二时，
最后一个不等式说明沿可逆矩阵逼近最大值时，逆矩阵的 Z 必趋于无穷。
-/
namespace OMA.S_mo_498613_c2

noncomputable def Z {n : ℕ} {K : Type} [Norm K] (A : Matrix (Fin n) (Fin n) K) : ℝ :=
  ∑ i, ∑ j, Real.sqrt ‖A i j‖

noncomputable def entryLp {n : ℕ} {K : Type} [Norm K] (p : ℝ)
    (A : Matrix (Fin n) (Fin n) K) : ℝ :=
  (∑ i, ∑ j, ‖A i j‖ ^ p) ^ (1 / p)

def Stochastic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j = 1

noncomputable def renyiHalf {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  2 * Real.log (∑ i, Real.sqrt (p i))

theorem main :
    (∀ (K : Type) [RCLike K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      Z A ^ 2 = entryLp (1 / 2) A ∧
      ∀ c : K, c ≠ 0 → IsUnit A.det →
        Z (c • A) = Real.sqrt ‖c‖ * Z A ∧
        Z (c • A)⁻¹ = (Real.sqrt ‖c‖)⁻¹ * Z A⁻¹) ∧
    ∀ (n : ℕ) [NeZero n],
      (∃ U : Matrix (Fin n) (Fin n) ℝ, Stochastic U ∧ Z U = n * Real.sqrt n) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ, Stochastic A →
        Z A = ∑ j, Real.exp (renyiHalf (fun i => A i j) / 2) ∧
        Z A ≤ n * Real.sqrt n ∧
        (Z A = n * Real.sqrt n ↔ ∀ i j, A i j = (n : ℝ)⁻¹) ∧
        (2 ≤ n → IsUnit A.det →
          Real.sqrt n ≤ 32 * (n * Real.sqrt n - Z A) * Z A⁻¹ ^ 4) := by sorry

end OMA.S_mo_498613_c2
