-- corrects: mo-71040
import Mathlib

namespace OMA.S_mo_71040_c2

open InnerProductSpace
open scoped RealInnerProductSpace

/-! 对偶化在实 Hilbert 空间的连续线性映射上满忠实。
Riesz 同构总能把对偶算子转成伴随算子。若直接沿原映射推送向量再拉回泛函，
则恰好在原映射为等距嵌入时恢复原 Riesz 泛函，无需满射。 -/

noncomputable def pull {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (f : X →L[ℝ] Y) :
    StrongDual ℝ Y →L[ℝ] StrongDual ℝ X :=
  (ContinuousLinearMap.compL ℝ X Y ℝ).flip f

theorem main : ∀ (X Y : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y],
    Function.Bijective (fun f : X →L[ℝ] Y => pull f) ∧
    ∀ f : X →L[ℝ] Y,
      (∀ φ : StrongDual ℝ Y, pull f φ =
        toDual ℝ X (f.adjoint ((toDual ℝ Y).symm φ))) ∧
      ((∀ x : X, pull f (toDual ℝ Y (f x)) = toDual ℝ X x) ↔
        ∀ x z : X, ⟪f x, f z⟫ = ⟪x, z⟫) := by sorry

end OMA.S_mo_71040_c2
