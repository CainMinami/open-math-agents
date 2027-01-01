-- corrects: mo-375223
import Mathlib

/-!
# 用有限点集上的差商条件刻画并延拓 Jacobian 的 Frobenius 范数界

对应 https://mathoverflow.net/questions/375223 编辑后的第 2、3 问。
固定 Lipschitz 常数 L 和 Frobenius 上界 K。对每个误差 ε，预先指定各中心
要检查的步长集合，几乎每个中心都要覆盖全部充分小的正步长。所有有限点集
共用同一组步长集合。每次只在该有限集上分配向量，保留已知数据，检查所有
点对的距离和所有可用的坐标差商。不同有限集的分配无需相容。
-/

namespace OMA.S_mo_375223_c2

open MeasureTheory
open scoped Topology NNReal

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n m : ℕ}

/-- 标准正交基方向上的差商模长平方和。 -/
noncomputable def energy (z : V m) (w : Fin n → V m) (t : ℝ) : ℝ :=
  ∑ i, ‖t⁻¹ • (w i - z)‖ ^ 2

/-- 全局判据。每个有限问题只使用 E 与该有限集交集上的函数值。 -/
def Global (L K : ℝ≥0) (E : Set (V n)) (f : V n → V m) : Prop :=
  ∃ scales : V n → ℝ → Set ℝ,
    (∀ᵐ x ∂volume, ∀ ε : ℝ, 0 < ε → scales x ε ∈ 𝓝[>] (0 : ℝ)) ∧
    ∀ S : Finset (V n), ∃ u : S → V m,
      (∀ x : S, x.val ∈ E → u x = f x.val) ∧
      LipschitzWith L u ∧
      ∀ (x : S) (ε t : ℝ), 0 < ε → t ∈ scales x.val ε →
        ∀ y : Fin n → S, (∀ i, (y i).val = x.val + t • EuclideanSpace.single i 1) →
          energy (u x) (fun i ↦ u (y i)) t ≤ (K : ℝ) ^ 2 + ε

/-- Jacobian 的 Frobenius 范数平方等于各列的欧氏范数平方和。 -/
def JacobianBound (K : ℝ≥0) (f : V n → V m) : Prop :=
  ∀ᵐ x ∂volume, DifferentiableAt ℝ f x ∧
    (∑ i : Fin n, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2) ≤ (K : ℝ) ^ 2

theorem main : ∀ (n m : ℕ), 0 < n → 0 < m → ∀ L K : ℝ≥0,
    (∀ f : V n → V m, LipschitzWith L f →
      (Global L K Set.univ f ↔ JacobianBound K f)) ∧
    (∀ (E : Set (V n)) (f : V n → V m), LipschitzOnWith L f E →
      (Global L K E f ↔ ∃ g : V n → V m, LipschitzWith L g ∧ Set.EqOn g f E ∧
        Global L K Set.univ g ∧ JacobianBound K g)) := by sorry

end OMA.S_mo_375223_c2
