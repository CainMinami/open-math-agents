-- corrects: mo-80340
import Mathlib

/-!
MathOverflow 80340. 两个已计算的矩阵项分别有逐元素相对误差上界 ε，
最后的减法按精确算术分析。给出各元素的最坏绝对前向误差（可达到）。
除以非零真值的绝对值即得相对误差界。模型不假定内部求逆一定稳定。

第二部分取 100 × 1 的单非零元更新。目标矩阵恒为单位阵，即使第一项
精确，修正项仅有 1/(t-1) 的相对误差也能使首个对角元完全丢失。
-/
namespace OMA.S_mo_80340_c2
open Matrix
noncomputable section

def correction {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin m) (Fin m) ℝ) :=
  A⁻¹ * U * (B⁻¹ + U.transpose * A⁻¹ * U)⁻¹ * U.transpose * A⁻¹

def errors (x y z ε : ℝ) : Set ℝ :=
  {e | ∃ a b : ℝ, |a - x| ≤ ε * |x| ∧ |b - y| ≤ ε * |y| ∧ e = |a - b - z|}

def D (t : ℝ) : Matrix (Fin 100) (Fin 100) ℝ :=
  diagonal fun i => if i = 0 then t⁻¹ else 1

def W (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ => 1 - t⁻¹

def sparseCol : Matrix (Fin 100) (Fin 1) ℝ := of fun i _ => if i = 0 then 1 else 0

theorem main :
    (∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin m) ℝ)
      (B : Matrix (Fin m) (Fin m) ℝ), A.PosDef → B.PosDef →
      ∀ ε : ℝ, 0 ≤ ε → ∀ i j,
      IsGreatest (errors (A⁻¹ i j) (correction A U B i j)
        ((A + U * B * U.transpose)⁻¹ i j) ε)
        (ε * (|A⁻¹ i j| + |correction A U B i j|))) ∧
    (∀ t : ℝ, 1 < t →
      (D t).PosDef ∧ (W t).PosDef ∧ D t + sparseCol * W t * sparseCol.transpose = 1 ∧
      (D t)⁻¹ 0 0 = t ∧ correction (D t) sparseCol (W t) 0 0 = t - 1 ∧
      (D t)⁻¹ 0 0 - (1 + (t - 1)⁻¹) * correction (D t) sparseCol (W t) 0 0 = 0) := by
  sorry

end
end OMA.S_mo_80340_c2
