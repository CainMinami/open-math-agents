-- corrects: mo-452110
import Mathlib

/-!
# 每个最大子式都非零的矩阵
原题 https://mathoverflow.net/questions/452110 未指定矩阵序列，以下判据可逐项使用。

Alexeev、Cahill 与 Mixon 在 Full Spark Frames (arXiv:1110.3548) 中研究
full spark 性质及 Vandermonde 构造。更新中所有方形子式非零的性质称为
total nonsingularity。证明时可以控制行组合的零点数，避免逐个计算行列式。
对于最大子式，还可以直接验证可逆换基后的 Vandermonde 结构。
-/

namespace OMA.S_mo_452110_c2

open Matrix

variable {K : Type} [Field K] {m n : ℕ}

def FullSpark (A : Matrix (Fin m) (Fin n) K) : Prop :=
  ∀ c : Fin m ↪ Fin n, LinearIndependent K (fun j => A.col (c j))

def TotallyNonsingular (A : Matrix (Fin m) (Fin n) K) : Prop :=
  ∀ (k : ℕ) (r : Fin k ↪ Fin m) (c : Fin k ↪ Fin n), (A.submatrix r c).det ≠ 0

open Classical in
/-- 每组非全零的系数所给出的行组合，零坐标数严格小于行数。 -/
def FewZeros (A : Matrix (Fin m) (Fin n) K) : Prop :=
  ∀ x : Fin m → K, x ≠ 0 → Fintype.card {j // (x ᵥ* A) j = 0} < m

theorem main :
    ∀ {K : Type} [Field K] {m n : ℕ}, m ≤ n → ∀ A : Matrix (Fin m) (Fin n) K,
      (FullSpark A ↔ ∀ c : Fin m ↪ Fin n, (A.submatrix id c).det ≠ 0) ∧
      (FullSpark A ↔ FewZeros A) ∧
      (TotallyNonsingular A ↔ ∀ (k : ℕ) (r : Fin k ↪ Fin m),
        FewZeros (A.submatrix r id)) ∧
      (TotallyNonsingular A → FullSpark A) ∧
      (∀ (B : Matrix (Fin m) (Fin m) K) (t : Fin n → K),
        B.det ≠ 0 → Function.Injective t →
        A = B * Matrix.of (fun (i : Fin m) (j : Fin n) => t j ^ i.val) →
        FullSpark A) := by sorry

end OMA.S_mo_452110_c2
