-- corrects: mo-59026
import Mathlib

/-!
MathOverflow 59026. 复平面域上的 Cauchy、Morera 与积分配对。
https://mathoverflow.net/questions/59026

采用复系数的光滑奇异立方链模型，正则性取 C²。连续映射的同伦就是参数方块，
其四条边按定向取和，常值边作为退化链消去。用代表元表述商上的良定义性。
对可微形式，边界上的周期检测闭性。对连续形式，所有圈上的周期检测恰当性。
对连续的 f dz，消灭边界刻画全纯性。
紧支撑形式按零延拓表示。原帖提出的紧支撑上同调到普通同调对偶的周期映射
在平面域上恒为零，且在穿孔平面上有非零核，故原帖所述的同构不能成立。
-/

namespace OMA.S_mo_59026_c2

open Set
open scoped unitInterval ContDiff

noncomputable section

abbrev Form := ℂ → ℂ →L[ℝ] ℂ
abbrev Edge := C(I, ℂ)
abbrev Chain := Edge →₀ ℂ

def asPath (p : Edge) : Path (p 0) (p 1) := ⟨p, rfl, rfl⟩

def edge (p : Edge) : Chain := Finsupp.single p 1

def period (η : Form) : Chain →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ fun p => curveIntegral η (asPath p)

/-- 对任意零次上链检验端点，以表示一维链的边界为零。 -/
def Cycle (U : Set ℂ) (c : Chain) : Prop :=
  (∀ p ∈ c.support, range p ⊆ U ∧ ContDiffOn ℝ 2 (asPath p).extend I) ∧
  ∀ F : ℂ → ℂ, Finsupp.linearCombination ℂ (fun p : Edge => F (p 1) - F (p 0)) c = 0

def faces {p q : Edge} (H : p.Homotopy q) : Chain :=
  edge p + edge (H.evalAt 1) - (edge q + edge (H.evalAt 0))

def Square {p q : Edge} (U : Set ℂ) (H : p.Homotopy q) : Prop :=
  range H ⊆ U ∧ ContDiffOn ℝ 2
    (fun x : ℝ × ℝ => IccExtend zero_le_one (H.extend x.1) x.2) (Icc 0 1)

def boundaries (U : Set ℂ) : Submodule ℂ Chain :=
  Submodule.span ℂ {c | (∃ z ∈ U, c = edge (ContinuousMap.const I z)) ∨
    ∃ (p q : Edge) (H : p.Homotopy q), Square U H ∧ c = faces H}

def dz (f : ℂ → ℂ) : Form := fun z => ContinuousLinearMap.mul ℝ ℂ (f z)

def ClosedOn (U : Set ℂ) (η : Form) : Prop :=
  ∀ z ∈ U, ∀ u v, fderiv ℝ η z u v = fderiv ℝ η z v u

def CompactIn {E : Type} [Zero E] (U : Set ℂ) (g : ℂ → E) : Prop :=
  HasCompactSupport g ∧ tsupport g ⊆ U

/-- 闭形式在所有圈上的周期均为零，却没有紧支撑原函数。 -/
def PeriodKernelNontrivial (U : Set ℂ) : Prop :=
  ∃ η : Form, ContDiff ℝ ∞ η ∧ CompactIn U η ∧ ClosedOn U η ∧
    (∀ c, Cycle U c → period η c = 0) ∧
    ¬ ∃ F : ℂ → ℂ, ContDiff ℝ ∞ F ∧ CompactIn U F ∧
      ∀ z ∈ U, HasFDerivAt F (η z) z

theorem main :
    (∀ U : Set ℂ, IsOpen U → IsConnected U →
      (∀ b ∈ boundaries U, Cycle U b) ∧
      (∀ η : Form, DifferentiableOn ℝ η U →
        (ClosedOn U η ↔ ∀ b ∈ boundaries U, period η b = 0)) ∧
      (∀ η : Form, ContinuousOn η U →
        ((∃ F : ℂ → ℂ, ∀ z ∈ U, HasFDerivAt F (η z) z) ↔
          ∀ c, Cycle U c → period η c = 0)) ∧
      (∀ η : Form, ContDiff ℝ ∞ η → CompactIn U η → ClosedOn U η →
        ∀ c, Cycle U c → period η c = 0) ∧
      (∀ f : ℂ → ℂ, ContinuousOn f U →
        (DifferentiableOn ℂ f U ↔ ∀ b ∈ boundaries U, period (dz f) b = 0)) ∧
      (∀ f g : ℂ → ℂ, DifferentiableOn ℂ f U → DifferentiableOn ℂ g U →
        Complex.IsExactOn (f - g) U →
        ∀ c d, Cycle U c → Cycle U d → c - d ∈ boundaries U →
          period (dz f) c = period (dz g) d)) ∧
    (∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ PeriodKernelNontrivial U) := by sorry

end
end OMA.S_mo_59026_c2
