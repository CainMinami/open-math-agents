-- corrects: mo-123085
import Mathlib

/-!
原题 https://mathoverflow.net/questions/123085
用 R 的所有普通特征向量刻画 S 的每个普通特征空间，并给出谱界。
最后说明仅凭 R 无法恢复主方向。固定全一相关矩阵时，任意严格正的
非恒定向量都能生成某个协方差矩阵唯一的非零特征值的特征空间，
而它甚至不是 R 的特征向量。
-/

open Matrix
namespace OMA.S_mo_123085_c2

theorem main : ∀ (n : ℕ) (d : Fin n → ℝ), (∀ i, 0 < d i) →
    (∀ (S R : Matrix (Fin n) (Fin n) ℝ), S.PosSemidef →
      (∀ i, S i i = d i ^ 2) → (∀ i j, R i j = S i j / (d i * d j)) →
      ∀ (l : ℝ) (x : Fin n → ℝ),
        (S *ᵥ x = l • x ↔
          ∀ (m : ℝ) (v : Fin n → ℝ), R *ᵥ v = m • v →
            m * (v ⬝ᵥ (fun i => d i * x i)) = l * (v ⬝ᵥ (fun i => x i / d i))) ∧
        (x ≠ 0 → S *ᵥ x = l • x →
          ∀ a b p q : ℝ, 0 ≤ a → 0 ≤ b →
            (∀ i, p ≤ S i i ∧ S i i ≤ q) →
            (∀ (m : ℝ) (v : Fin n → ℝ), v ≠ 0 → R *ᵥ v = m • v → a ≤ m ∧ m ≤ b) →
            a * p ≤ l ∧ l ≤ b * q)) ∧
    ((∃ i j, d i ≠ d j) →
      let J : Matrix (Fin n) (Fin n) ℝ := of fun _ _ => 1
      ∃ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef ∧
        (∀ i, S i i = d i ^ 2) ∧ (∀ i j, J i j = S i j / (d i * d j)) ∧
        S *ᵥ d = (d ⬝ᵥ d) • d ∧
        (∀ (l : ℝ) (x : Fin n → ℝ), l ≠ 0 → S *ᵥ x = l • x → ∃ c : ℝ, x = c • d) ∧
        (∀ m : ℝ, J *ᵥ d ≠ m • d)) := by sorry

end OMA.S_mo_123085_c2
