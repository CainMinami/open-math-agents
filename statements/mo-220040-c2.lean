-- corrects: mo-220040
import Mathlib

/-!
MathOverflow 220040. 在环境矩阵空间中求导。左平移将单位元处的
无迹斜 Hermite 矩阵 X 送到 U 处的切向量 U * X。
因此奇点恰为至少有一个这样的切向量不在微分像中的点。
-/
namespace OMA.S_mo_220040_c2

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ
abbrev Params := Fin 2 → ℝ

def su4 : Set Mat := {X | star X = -X ∧ X.trace = 0}

noncomputable def V (a b : Mat) (w : Params) : Mat :=
  exp (a + w 1 • b) * exp (a + w 0 • b)

def singularSet (a b : Mat) : Set Params :=
  {w | ∃ X ∈ su4, ∀ v : Params, fderiv ℝ (V a b) w v ≠ V a b w * X}

def generates (a b : Mat) : Prop :=
  letI : LieRing Mat := LieRing.ofAssociativeRing
  (LieSubalgebra.lieSpan ℝ Mat {a, b} : Set Mat) = su4

theorem main : ∀ a b : Mat, a ∈ su4 → b ∈ su4 →
    generates a b →
    (∀ w, V a b w ∈ specialUnitaryGroup (Fin 4) ℂ) ∧
    Differentiable ℝ (V a b) ∧ singularSet a b = Set.univ := by sorry

end OMA.S_mo_220040_c2
