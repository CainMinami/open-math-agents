-- corrects: mo-302806
import Mathlib

/-!
# 不定型空间中有序子空间对的完整不变量

https://mathoverflow.net/questions/302806

用实对称双线性型 B 表示二次型 x ↦ B x x。取环境空间的一组基以及
两个子空间各自的一组基，记录环境 Gram 矩阵及两个基的坐标矩阵。
所有可能的三元组构成广义角度。这里给出矩阵等价类形式的分类，
不要求选出规范代表。环境基保留了退化子空间在整个空间中的配对信息。
-/

namespace OMA.S_mo_302806_c2

open Module

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def angle (B : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V) (n m k : ℕ) :
    Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin k) ℝ) :=
  {p | ∃ (b : Basis (Fin n) ℝ V) (u : Basis (Fin m) ℝ U) (w : Basis (Fin k) ℝ W),
    p = (Matrix.of fun i j => B (b i) (b j),
         Matrix.of fun i j => b.repr (u j : V) i,
         Matrix.of fun i j => b.repr (w j : V) i)}

theorem main : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V), B.IsSymm → B.Nondegenerate →
    (∃ x, 0 < B x x) → (∃ y, B y y < 0) →
    ∀ U W U' W' : Submodule ℝ V,
    (∀ n m k, angle B U W n m k = angle B U' W' n m k) ↔
      ∃ g : V ≃ₗ[ℝ] V, (∀ x y, B (g x) (g y) = B x y) ∧
        U.map g.toLinearMap = U' ∧ W.map g.toLinearMap = W' := by sorry

end OMA.S_mo_302806_c2
