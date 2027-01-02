-- corrects: mo-48394
import Mathlib

/-!
# 算子范数与整数向量的高度
原题 https://mathoverflow.net/questions/48394

高度取各坐标绝对值的最大值。精确取等即使对二元矩阵也可能无解，
无论允许多大高度。近似结论覆盖所有整数矩阵，包括二元矩阵，
高度上界只依赖列数。取 k 为向上取整的列数平方根即可。
-/

namespace OMA.S_mo_48394_c2

noncomputable def op {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.toEuclideanLin (A.map (fun a => (a : ℝ)))).toContinuousLinearMap

noncomputable def vec {n : ℕ} (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (z i : ℝ))

theorem main :
    (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ ∃ A : Matrix (Fin m) (Fin n) ℤ,
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      ∀ z : Fin n → ℤ, z ≠ 0 → ‖op A (vec z)‖ < ‖op A‖ * ‖vec z‖) ∧
    (∀ m n : ℕ, 0 < n → ∀ A : Matrix (Fin m) (Fin n) ℤ,
      ∀ k : ℕ, n ≤ k ^ 2 → ∃ z : Fin n → ℤ, z ≠ 0 ∧
        (∀ i, |z i| ≤ 4 * (k : ℤ)) ∧
        (1 / 10 : ℝ) * ‖op A‖ * ‖vec z‖ ≤ ‖op A (vec z)‖) := by sorry

end OMA.S_mo_48394_c2
