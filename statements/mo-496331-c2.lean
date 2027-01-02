-- corrects: mo-496331
import Mathlib

/-!
在任意局部坐标中，A y 是 Killing 场的取值映射，Γ 是该点的
Levi-Civita 联络系数。乘积公式对任意光滑丛映射和联络都成立，
无需对称性。冻结 φ 后的协变导数正是误差项。

双曲面部分使用环境空间中的局部延拓。u 是拉回映射，F 是
so(2,1) 值函数。P 为切投影，P d 是诱导度量的 Levi-Civita 联络。
对称配对公式允许在奇异向量方向逐项加权，解释伸展映射论文中的消项。
最后在双曲面顶点取恒定旋转生成元，沿实际切向量检验未配对等式。
-/
namespace OMA.S_mo_496331_c2
noncomputable section
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def cov (Γ : E →L[ℝ] E →L[ℝ] E) (Y : E → E) (x v : E) :=
  fderiv ℝ Y x v + Γ v (Y x)

abbrev V := (ℝ × ℝ) × ℝ
abbrev Mat := V →L[ℝ] V
def B (x y : V) := x.1.1*y.1.1 + x.1.2*y.1.2 - x.2*y.2
def H (x : V) := B x x = -1 ∧ 0 < x.2
def skew (a : Mat) := ∀ v w, B (a v) w + B v (a w) = 0
def P (x y : V) := y + B y x • x
def D (u Y : E → V) (x v : E) := P (u x) (fderiv ℝ Y x v)
def rot : Mat :=
  let q := ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  ((-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp q)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp q)).prod 0

theorem main :
    (∀ (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      (A : E → G →L[ℝ] E) (φ : E → G) (Γ : E →L[ℝ] E →L[ℝ] E) (x v : E),
      DifferentiableAt ℝ A x → DifferentiableAt ℝ φ x →
      A x (fderiv ℝ φ x v) =
        cov Γ (fun y => A y (φ y)) x v - cov Γ (fun y => A y (φ x)) x v) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (u : E → V) (F : E → Mat) (x : E),
      H (u x) → DifferentiableAt ℝ u x → DifferentiableAt ℝ F x →
      skew (F x) → ∀ v w : E,
      B (fderiv ℝ u x v) (u x) = 0 → B (fderiv ℝ u x w) (u x) = 0 →
      let Y := fun y => F y (u y)
      let R := fun t => D u Y x t - fderiv ℝ F x t (u x)
      skew (fderiv ℝ F x v) → skew (fderiv ℝ F x w) →
      R v = P (u x) (F x (fderiv ℝ u x v)) ∧
      B (R v) (fderiv ℝ u x w) + B (R w) (fderiv ℝ u x v) = 0) ∧
    (let p : V := ((0,0),1)
     let v : V := ((1,0),0)
     let F := fun _ : V => rot
     H p ∧ B v p = 0 ∧ skew rot ∧ ContDiff ℝ ⊤ F ∧
       D id (fun y => F y y) p v ≠ fderiv ℝ F p v p) := by sorry
end
end OMA.S_mo_496331_c2
