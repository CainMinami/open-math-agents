-- corrects: mo-395400
import Mathlib

/-!
一般期望线性规划的强对偶。任取可积收益 f 和可积矩系数构成的凸锥 C，
无需闭性或严格可行性。任意族矩条件可取其非负有限线性组合生成的锥。
原题取 f 为常数 1，C 为 X 生成的射线，此时 Y = λX。
L¹ 使用几乎处处相等的等价类。对偶中的 Λ 是箱约束的随机乘子，
Λ ≥ f + Y 正是对非负决策取上确界后得到的有限性条件。
-/

namespace OMA.S_mo_395400_c2
open MeasureTheory Set

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def payoff (Q : Ω → ℝ) (X : Lp ℝ 1 μ) : ℝ :=
  ∫ ω, X ω * Q ω ∂μ

def feasible (C : PointedCone ℝ (Lp ℝ 1 μ)) (Q : Ω → ℝ) : Prop :=
  AEStronglyMeasurable Q μ ∧ (∀ᵐ ω ∂μ, Q ω ∈ Icc (0 : ℝ) 1) ∧
    ∀ Y ∈ C, 0 ≤ payoff Q Y

def dualValues (f : Lp ℝ 1 μ) (C : PointedCone ℝ (Lp ℝ 1 μ)) : Set ℝ :=
  {z | ∃ Y ∈ C, ∃ Λ : Lp ℝ 1 μ, 0 ≤ Λ ∧ f + Y ≤ Λ ∧ (∫ ω, Λ ω ∂μ) = z}

theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (f : Lp ℝ 1 μ) (C : PointedCone ℝ (Lp ℝ 1 μ)),
      ∃ Q, feasible C Q ∧ (∀ R, feasible C R → payoff R f ≤ payoff Q f) ∧
        IsGLB (dualValues f C) (payoff Q f) := by sorry

end OMA.S_mo_395400_c2
