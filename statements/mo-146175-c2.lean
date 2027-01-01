-- corrects: mo-146175
import Mathlib

/-!
按实特征值降序排列的要求，取实对称高斯扰动。上三角（含对角线）
各项独立且服从 N(0,1)，下三角由对称性确定。底矩阵可以是任意复 Hermitian 矩阵。

每个维数只选一次函数 f，给出对所有底矩阵一致的小间距概率界。
给定失败概率 δ，间距下界为 δ · f(ε)，其中 f(ε) 至少为 ε / (8(n+1)³)。
特别地，取 δ = 1/(n+2)，则间距下界 f(ε)/(n+2) 对所有 A 通用，
成功概率至少为 1 − 1/(n+2)，随维数增大趋于 1。
-/

namespace OMA.S_mo_146175_c2

noncomputable def perturbed {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ)
    (x : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => A i j + (ε : ℂ) * (x (min i j, max i j) : ℂ)

theorem main :
    ∀ n : ℕ, ∃ f : ℝ → ℝ,
      (∀ ε : ℝ, 0 < ε → 0 < f ε ∧ ε / (8 * ((n : ℝ) + 1) ^ 3) ≤ f ε) ∧
      ∀ (A : Matrix (Fin n) (Fin n) ℂ), A.IsHermitian →
        ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → δ < 1 →
          1 - ENNReal.ofReal δ ≤
            (MeasureTheory.Measure.pi
              (fun _ : Fin n × Fin n => ProbabilityTheory.gaussianReal 0 1))
              {x | ∃ h : (perturbed A ε x).IsHermitian,
                ∀ i j : Fin (Fintype.card (Fin n)), i < j →
                  δ * f ε ≤ h.eigenvalues₀ i - h.eigenvalues₀ j} := by
  sorry

end OMA.S_mo_146175_c2
