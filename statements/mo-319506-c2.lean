-- corrects: mo-319506
import Mathlib

/-!
MathOverflow 319506. 在标准定向欧氏平面上，给出任意 C¹ 参数曲线的
Hodge 伴随流的法向表示，并否定普遍存在的几何链伴随。
坐标对表示 a dx + b dy，故 ⋆dx = dy，⋆dy = -dx。
法向量含弧长因子，即把速度顺时针旋转直角，无须假设速度非零。
水平线段上的估计给出零阶流的连续性。允许任意实权和非单射的
C¹ 奇异单形，这包含有限光滑奇异链以及分段光滑曲线。
-/
namespace OMA.S_mo_319506_c2
open scoped ContDiff
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Form := (Plane → ℝ) × (Plane → ℝ)

def SmoothForm (α : Form) : Prop :=
  ContDiff ℝ ∞ α.1 ∧ ContDiff ℝ ∞ α.2

def hodge (α : Form) : Form := (fun p => -α.2 p, α.1)

structure Arc where
  x : ℝ → ℝ
  y : ℝ → ℝ
  dx : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ x t
  dy : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ y t
  cx : ContinuousOn (deriv x) (Set.Icc 0 1)
  cy : ContinuousOn (deriv y) (Set.Icc 0 1)

def lineIntegral (γ : Arc) (α : Form) : ℝ :=
  ∫ t in (0 : ℝ)..1, α.1 (γ.x t, γ.y t) * deriv γ.x t +
    α.2 (γ.x t, γ.y t) * deriv γ.y t

def normalCurrent (γ : Arc) (α : Form) : ℝ :=
  ∫ t in (0 : ℝ)..1, α.1 (γ.x t, γ.y t) * deriv γ.y t +
    α.2 (γ.x t, γ.y t) * (-deriv γ.x t)

def segment : Arc where
  x := id
  y := fun _ => 0
  dx := fun _ _ => differentiableAt_id
  dy := fun _ _ => differentiableAt_const _
  cx := by simp [continuousOn_const]
  cy := by simp [continuousOn_const]

theorem main :
    (∀ γ : Arc, ∀ α : Form, SmoothForm α →
      lineIntegral γ (hodge α) = normalCurrent γ α) ∧
    (∀ α : Form, SmoothForm α → ∀ B : ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |α.2 (t, 0)| ≤ B) →
      |normalCurrent segment α| ≤ B) ∧
    ¬ ∃ (m : ℕ) (γ : Fin m → Arc) (w : Fin m → ℝ),
      ∀ α : Form, SmoothForm α →
        lineIntegral segment (hodge α) = ∑ i, w i * lineIntegral (γ i) α := by
  sorry

end
end OMA.S_mo_319506_c2
