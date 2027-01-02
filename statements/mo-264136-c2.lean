-- corrects: mo-264136
import Mathlib

/-!
MathOverflow 264136 (https://mathoverflow.net/questions/264136)

用满列秩矩阵 A 表示其列空间。imageVec 等于正交投影乘以 Gram 行列式，
这一公共因子在余弦中消去。排除零投影后，以所有有序对的余弦残差平方和为目标。

预算 b 限制各项分子的绝对值和正分母均不超过 b。遍历网格，过滤无效矩阵，
保留损失最小的一个，空集返回 none。这里采用精确实数比较，搜索量随维数指数增长。
-/
namespace OMA.S_mo_264136_c2
open Matrix
abbrev Mat (n k : ℕ) := Matrix (Fin n) (Fin k) ℝ
noncomputable def gram {n k} (A : Mat n k) := A.transpose * A

noncomputable def imageVec {n k} (A : Mat n k) (x : Fin n → ℝ) :=
  (A * (gram A).adjugate * A.transpose).mulVec x

noncomputable def dot {n} (x y : Fin n → ℝ) := ∑ t, x t * y t

noncomputable def valid {n k m} (v : Fin m → Fin n → ℝ) (A : Mat n k) : Prop :=
  (gram A).det ≠ 0 ∧
    ∀ i, 0 < dot (imageVec A (v i)) (imageVec A (v i))

noncomputable def loss {n k m} (v : Fin m → Fin n → ℝ)
    (d : Fin m → Fin m → ℝ) (A : Mat n k) :=
  ∑ i, ∑ j,
    (dot (imageVec A (v i)) (imageVec A (v j)) /
      (Real.sqrt (dot (imageVec A (v i)) (imageVec A (v i))) *
       Real.sqrt (dot (imageVec A (v j)) (imageVec A (v j)))) - d i j)^2

def castMat {n k} (Q : Matrix (Fin n) (Fin k) ℚ) : Mat n k := fun i j => Q i j

def alphabet (b : ℕ) : Finset ℚ :=
  let r := Finset.range (b + 1)
  (r ×ˢ r ×ˢ Finset.range b).image
    (fun p => ((p.1 : ℚ) - p.2.1) / ((p.2.2 + 1 : ℕ) : ℚ))

abbrev QMat (n k : ℕ) := Matrix (Fin n) (Fin k) ℚ

def grid (n k b : ℕ) : Finset (QMat n k) :=
  (Finset.univ : Finset (Fin n → Fin k → ↥(alphabet b))).image
    (fun f => Matrix.of fun i j => (f i j : ℚ))

open Classical in
noncomputable def candidates {n m} (k b : ℕ) (v : Fin m → Fin n → ℝ) :=
  (grid n k b).filter (fun Q => valid v (castMat Q))

noncomputable def search {n m} (k b : ℕ) (v : Fin m → Fin n → ℝ)
    (d : Fin m → Fin m → ℝ) : Option (QMat n k) :=
  (candidates k b v).toList.argmin (fun Q => loss v d (castMat Q))

theorem main : ∀ (n k m : ℕ) (v : Fin m → Fin n → ℝ) (d : Fin m → Fin m → ℝ),
    (∃ A : Mat n k, valid v A) → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ b ≥ N, ∃ Q : QMat n k,
      search k b v d = some Q ∧ Q ∈ grid n k b ∧ valid v (castMat Q) ∧
      (∀ R ∈ grid n k b, valid v (castMat R) →
        loss v d (castMat Q) ≤ loss v d (castMat R)) ∧
      sInf (loss v d '' {A : Mat n k | valid v A}) ≤ loss v d (castMat Q) ∧
      loss v d (castMat Q) < sInf (loss v d '' {A : Mat n k | valid v A}) + ε := by sorry
end OMA.S_mo_264136_c2
