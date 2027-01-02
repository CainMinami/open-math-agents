-- corrects: mo-202487
import Mathlib

/-!
# 用两个圆的方程判定 Hopf 链环

原题 https://mathoverflow.net/questions/202487

在三维欧氏空间中，输入圆是过球心的平面与正半径球面的交线。
判据要求在两个圆的平面上找到一个对两球的幂相等且为负的公共点。
等幂方程中 ‖x‖² 抵消，故只需在三维空间解三个线性方程，并检查
解集是否与第一个开圆盘相交。

用 Mathlib 的逆球极投影将空间嵌入其单点紧化 S³，投影极点 N 任意。

链环无定向，保留两个分量的次序。可分离指经环境同胚后两分量处于
赤道二球面的两侧。Hopf 型指有从恒等映射出发的环境同痕把两分量
分别送至两个标准坐标圆。同痕用保持时间坐标的圆柱自同胚表示。
-/

noncomputable section
namespace OMA.S_mo_202487_c2

open Metric
open scoped RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev E := EuclideanSpace ℝ (Fin 4)
abbrev S := sphere (0 : E) 1

structure Round where
  c : Space
  n : Space
  r : ℝ
  normal_ne : n ≠ 0
  radius_pos : 0 < r

def Round.points (C : Round) : Set Space :=
  {x | ⟪C.n, x - C.c⟫ = 0 ∧ ‖x - C.c‖ ^ 2 = C.r ^ 2}

def frame (N : S) : Space ≃ₗᵢ[ℝ] (ℝ ∙ (N : E))ᗮ :=
  letI : Fact (Module.finrank ℝ E = 3 + 1) := ⟨by simp [E]⟩
  (OrthonormalBasis.fromOrthogonalSpanSingleton 3 (ne_zero_of_mem_unit_sphere N)).repr.symm

def embed (N : S) (x : Space) : S :=
  stereoInvFun (norm_eq_of_mem_sphere N) (frame N x)

def Round.linkComponent (C : Round) (N : S) : Set S := embed N '' C.points

def test (A B : Round) : Prop :=
  ∃ x : Space, ⟪A.n, x - A.c⟫ = 0 ∧ ⟪B.n, x - B.c⟫ = 0 ∧
    ‖x - A.c‖ ^ 2 - A.r ^ 2 = ‖x - B.c‖ ^ 2 - B.r ^ 2 ∧
    ‖x - A.c‖ ^ 2 < A.r ^ 2

def Split (A B : Set S) : Prop :=
  ∃ (h : S ≃ₜ S) (f : E →L[ℝ] ℝ), f ≠ 0 ∧
    (∀ x ∈ A, f (h x : E) < 0) ∧ (∀ y ∈ B, 0 < f (h y : E))

def first : Set S := {x | x.val 0 = 0 ∧ x.val 1 = 0}
def second : Set S := {x | x.val 2 = 0 ∧ x.val 3 = 0}

def Hopf (A B : Set S) : Prop :=
  ∃ H : (unitInterval × S) ≃ₜ (unitInterval × S),
    (∀ p, (H p).1 = p.1) ∧ (∀ x, H (0, x) = (0, x)) ∧
    (∀ x, x ∈ A ↔ (H (1, x)).2 ∈ first) ∧
    (∀ x, x ∈ B ↔ (H (1, x)).2 ∈ second)

theorem main :
    ∀ (A B : Round), Disjoint A.points B.points → ∀ N : S,
      (test A B ↔ ¬ Split (A.linkComponent N) (B.linkComponent N)) ∧
      (test A B ↔ Hopf (A.linkComponent N) (B.linkComponent N)) := by
  sorry

end OMA.S_mo_202487_c2
