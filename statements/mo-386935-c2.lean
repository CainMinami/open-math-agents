-- corrects: mo-386935
import Mathlib

/-!
# 两个独立 Wishart 型矩阵的 Hadamard 积

原题 https://mathoverflow.net/questions/386935

每行独立抽取一对相互独立的标准高斯向量，分别作为 A 和 B 的行。
用 Rayleigh 商表述最小特征值。pq < n 时它恒为零。pq ≥ n 时，
对任意 t > 0，以至多 4nt 的概率低于 t⁴/(npq)。
例如取 t = δ/(4n) 给出置信度 1-δ 下的显式正下界，未断言最优性。
-/

namespace OMA.S_mo_386935_c2

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

abbrev Rows (n p q : ℕ) := Fin n → (Fin p → ℝ) × (Fin q → ℝ)

noncomputable def law (n p q : ℕ) : Measure (Rows n p q) :=
  Measure.pi fun _ : Fin n =>
    (Measure.pi fun _ : Fin p => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin q => gaussianReal 0 1)

noncomputable def gram {n p q : ℕ} (r : Rows n p q) : Matrix (Fin n) (Fin n) ℝ :=
  let A : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i => (r i).1
  let B : Matrix (Fin n) (Fin q) ℝ := Matrix.of fun i => (r i).2
  Matrix.hadamard (A * Aᵀ) (B * Bᵀ)

theorem main :
    ∀ n p q : ℕ, max p q < n →
      (p * q < n → ∀ r : Rows n p q,
        (∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (gram r *ᵥ x)) ∧
        ∃ x : Fin n → ℝ, x ≠ 0 ∧ gram r *ᵥ x = 0) ∧
      (n ≤ p * q → ∀ t : ℝ, 0 < t →
        law n p q {r | ∃ x : Fin n → ℝ,
          x ⬝ᵥ (gram r *ᵥ x) < t ^ 4 / ((n : ℝ) * p * q) * (x ⬝ᵥ x)} ≤
            ENNReal.ofReal (4 * n * t)) := by sorry

end OMA.S_mo_386935_c2
