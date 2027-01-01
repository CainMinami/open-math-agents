-- corrects: mo-85452
import Mathlib

/-!
在给定自伴扩张的前提下，用系数决定的弱方程和扩张的边界参数描述算子核。
不假设可微性本身保证微分表达式属于 L²，也不假设扩张唯一。
-/
noncomputable section
open MeasureTheory
namespace OMA.S_mo_85452_c2

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Space (d : ℕ) := Lp ℂ 2 (volume : Measure (Point d))
abbrev Pairs (d : ℕ) := Space d × Space d

def divergenceForm {d : ℕ} (a : Point d → ℝ) (f : Point d → ℂ) (x : Point d) : ℂ :=
  ∑ j : Fin d,
    fderiv ℝ (fun y => a y • fderiv ℝ f y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single j 1)

def Represents {d : ℕ} (a : Point d → ℝ) (f : Point d → ℂ) (p : Pairs d) : Prop :=
  (p.1 : Point d → ℂ) =ᵐ[volume] f ∧
  (p.2 : Point d → ℂ) =ᵐ[volume] divergenceForm a f

def ExtendsDivergence {d : ℕ} (a : Point d → ℝ) (L : Space d →ₗ.[ℂ] Space d) : Prop :=
  ∀ f : Point d → ℂ, ContDiff ℝ 2 f → HasCompactSupport f →
    ∃ p ∈ L.graph, Represents a f p

def tests {d : ℕ} (a : Point d → ℝ) : Submodule ℂ (Pairs d) :=
  Submodule.span ℂ {p | ∃ f : Point d → ℂ,
    ContDiff ℝ 2 f ∧ HasCompactSupport f ∧ Represents a f p}

/-- 对每个测试对 (f, Df)，要求 ⟪Df,u⟫ = ⟪f,v⟫ 且 ⟪Df,v⟫ = -⟪f,u⟫。
即弱方程 Du = v, Dv = -u，不涉及扩张的定义域。 -/
def defect {d : ℕ} (a : Point d → ℝ) : Submodule ℂ (Pairs d) :=
  (tests a).adjoint ⊓ (tests a).adjoint.comap
    ((LinearMap.snd ℂ (Space d) (Space d)).prod (-LinearMap.fst ℂ (Space d) (Space d)))

/-- 边界条件是在缺陷空间内等于自身 Green 型零化子的子空间。 -/
def Boundary {d : ℕ} (a : Point d → ℝ) (B : Submodule ℂ (Pairs d)) : Prop :=
  B = defect a ⊓ B.adjoint

/-- 核由测试对加上满足边界条件的弱解对构成。取第一坐标即得函数核。 -/
def coreGraph {d : ℕ} (a : Point d → ℝ) (B : Submodule ℂ (Pairs d)) :=
  tests a ⊔ B

theorem main :
    ∀ (d : ℕ) (a : Point d → ℝ) (L : Space d →ₗ.[ℂ] Space d),
      (∀ x, 0 < a x) → Differentiable ℝ a → ExtendsDivergence a L → IsSelfAdjoint L →
      (∀ B : Submodule ℂ (Pairs d), Boundary a B →
        (coreGraph a B).topologicalClosure = (coreGraph a B).adjoint) ∧
      ∃! B : Submodule ℂ (Pairs d), Boundary a B ∧
        (coreGraph a B).topologicalClosure = L.graph := by sorry

end OMA.S_mo_85452_c2
