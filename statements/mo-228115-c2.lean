-- corrects: mo-228115
import Mathlib

/-!
# 求置换矩阵与正交矩阵的 Kronecker 积的最佳 Frobenius 逼近

原题来自 Nick，https://mathoverflow.net/questions/228115 (CC BY-SA 3.0)。
本版改写自 @connoranderson 的 mo-228115，直接求原帖所列的 argmin。

用 (a,i) 编号行、(b,j) 编号列，置换矩阵第 a 行的 1 在第 p a 列。
对每个置换把这 m 个位置的 n × n 块相加为 S，求 SᵀS 的正交特征基 V。
保留奇异值之和最大的所有置换。对每个保留的置换，将 S V 的非零列
除以对应的奇异值，再在零列处任意补齐正交标架 U，输出 (p, U Vᵀ)。
这里的 outputs 收集所有并列及补齐方式，使用精确实数运算。
-/

namespace OMA.S_mo_228115_c2
open Matrix Finset
open scoped Kronecker

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Blocks (m n : ℕ) := Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ
abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)
abbrev Orth (n : ℕ) := unitary (Sq n)

noncomputable def permMatrix {m : ℕ} (p : Perm m) : Sq m :=
  Matrix.of fun a b => if p a = b then 1 else 0

noncomputable def frobenius {m n : ℕ} (B : Blocks m n) : ℝ :=
  Real.sqrt (∑ a, ∑ b, ∑ i, ∑ j, B (a, i) (b, j) ^ 2)

noncomputable def blockSum {m n : ℕ} (A : Blocks m n) (p : Perm m) : Sq n :=
  Matrix.of fun i j => ∑ a, A (a, i) (p a, j)

noncomputable def rightBasis {n : ℕ} (S : Sq n) : Orth n :=
  (Matrix.isHermitian_conjTranspose_mul_self S).eigenvectorUnitary

noncomputable def sigma {n : ℕ} (S : Sq n) (j : Fin n) : ℝ :=
  Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self S).eigenvalues j)

noncomputable def weight {m n : ℕ} (A : Blocks m n) (p : Perm m) : ℝ :=
  ∑ j, sigma (blockSum A p) j

noncomputable def winners {m n : ℕ} (A : Blocks m n) : Finset (Perm m) :=
  univ.filter fun p => ∀ r, weight A r ≤ weight A p

/-- 第 j 列满足 S vⱼ = σⱼ uⱼ。若 σⱼ 为零，uⱼ 只受正交性限制。 -/
def Completes {n : ℕ} (S : Sq n) (U : Orth n) : Prop :=
  ∀ i j, (S * (rightBasis S : Sq n)) i j = sigma S j * (U : Sq n) i j

def outputs {m n : ℕ} (A : Blocks m n) : Set (Perm m × Orth n) :=
  {x | x.1 ∈ winners A ∧ ∃ U : Orth n, Completes (blockSum A x.1) U ∧
    x.2 = U * (rightBasis (blockSum A x.1))⁻¹}

theorem main :
    ∀ (m n : ℕ) (A : Blocks m n),
      (outputs A).Nonempty ∧
      outputs A = {x : Perm m × Orth n | ∀ (r : Perm m) (R : Orth n),
        frobenius (A - permMatrix x.1 ⊗ₖ (x.2 : Sq n)) ≤
        frobenius (A - permMatrix r ⊗ₖ (R : Sq n))} := by sorry

end OMA.S_mo_228115_c2
