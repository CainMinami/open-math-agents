-- corrects: mo-41896
import Mathlib

/-!
MathOverflow 41896, Multi-variate secant method for solving F(x)=0.
对每一步都能唯一确定的无限迭代，初值充分接近简单零点能否保证收敛到该点？
归一化权重唯一且加权函数值为零，等价于图像单形所在的仿射平面与水平面横截于一点。
若一般情形下连局部收敛也不成立，就无法保证统一的收敛阶。
-/
namespace OMA.S_mo_41896_c2

abbrev V (n : ℕ) := Fin n → ℝ

def SecantStep {n : ℕ} (F : V n → V n) (p : Fin (n+1) → V n) (q : V n) : Prop :=
  ∃ w : Fin (n+1) → ℝ, (∑ i, w i) = 1 ∧ (∑ i, w i • F (p i)) = 0 ∧
    q = ∑ i, w i • p i ∧
    ∀ u : Fin (n+1) → ℝ, (∑ i, u i) = 1 → (∑ i, u i • F (p i)) = 0 → u = w

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (F : V n → V n) (z : V n)
    (A : V n ≃L[ℝ] V n), ContDiffAt ℝ 2 F z → F z = 0 →
    HasFDerivAt F A.toContinuousLinearMap z →
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℕ → V n,
      (∀ i ≤ n, ‖x i - z‖ < δ) →
      (∀ k, SecantStep F (fun i : Fin (n+1) => x (k+i.val)) (x (k+n+1))) →
      Filter.Tendsto x Filter.atTop (nhds z) := by sorry

end OMA.S_mo_41896_c2
