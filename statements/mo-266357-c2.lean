-- corrects: mo-266357
import Mathlib

/-!
原题 https://mathoverflow.net/questions/266357
列指标分成保留的 r 维和舍弃的 s 维。V 是基点处选定的正交特征基，扰动时保持固定。
在此坐标系内，P X 是 XᵀX 的前 r 维正交谱投影。用投影的迹表示维数，
用最大化保留能量刻画主子空间，这等价于最小化 ‖X - X P‖²_F。
投影与 Gram 矩阵交换。允许在重根处任意选取主子空间。
结论在原坐标中计算最佳秩至多 r 逼近的 Fréchet 导数的迹。
阈值 t 分隔两个谱块，块内无需单根。零特征值在修正项中贡献为零。
-/
namespace OMA.S_mo_266357_c2
open Matrix
open scoped Matrix.Norms.Frobenius

abbrev Col (r s : ℕ) := Fin r ⊕ Fin s
abbrev Mat (n r s : ℕ) := Matrix (Fin n) (Col r s) ℝ
abbrev Sq (r s : ℕ) := Matrix (Col r s) (Col r s) ℝ

def Projector {r s : ℕ} (Q : Sq r s) : Prop :=
  Qᵀ = Q ∧ Q * Q = Q ∧ Q.trace = (r : ℝ)

def Principal {n r s : ℕ} (X : Mat n r s) (Q : Sq r s) : Prop :=
  Projector Q ∧ Xᵀ * X * Q = Q * (Xᵀ * X) ∧
  ∀ R : Sq r s, Projector R → (Xᵀ * X * R).trace ≤ (Xᵀ * X * Q).trace

noncomputable def fit {n r s : ℕ} (V : Sq r s) (P : Mat n r s → Sq r s)
    (Z : Mat n r s) : Mat n r s := Z * V * P (Z * V) * Vᵀ

theorem main : ∀ (n r s : ℕ) (Y : Mat n r s) (V : Sq r s)
    (d : Col r s → ℝ) (t : ℝ) (P : Mat n r s → Sq r s),
    1 ≤ r → r ≤ Y.rank → Vᵀ * V = 1 → V * Vᵀ = 1 →
    (Y * V)ᵀ * (Y * V) = diagonal d →
    (∀ k, t < d (.inl k)) → (∀ l, d (.inr l) < t) →
    (∀ X, Principal X (P X)) →
    DifferentiableAt ℝ (fit V P) Y ∧
    LinearMap.trace ℝ _ (fderiv ℝ (fit V P) Y).toLinearMap =
      (r : ℝ) * (n + (s : ℝ)) +
      2 * ∑ k : Fin r, ∑ l : Fin s, d (.inr l) / (d (.inl k) - d (.inr l)) := by
  sorry

end OMA.S_mo_266357_c2
