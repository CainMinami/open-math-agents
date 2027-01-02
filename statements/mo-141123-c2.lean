-- corrects: mo-141123
import Mathlib

/-!
Qualitative weakenings of probabilistic independence, https://mathoverflow.net/questions/141123
Credit: @pankajarm
This is a partial answer to the request for basic properties and alternative formulations: it is not a literature survey.
For real random variables, `Abs3` is condition (3) of the question, `Abs4` is condition (4), and (2) is their conjunction.
Part 1: (3) always holds when one variable takes countably many values almost surely.
Part 2: when both variables do, (4), and hence (2), says that two values of positive probability occur together
with positive probability.
Part 3: the pair `(X, X)` satisfies (3) exactly when `X` takes countably many values almost surely.
Part 4: `(X, X)` satisfies (4) exactly when `X` is independent of itself, i.e. almost surely constant.
-/

namespace OMA.S_mo_141123_c2

open MeasureTheory ProbabilityTheory

variable {Ω : Type} [MeasurableSpace Ω]

/-- The joint law of `(X, Y)`. -/
noncomputable def joint (μ : Measure Ω) (X Y : Ω → ℝ) : Measure (ℝ × ℝ) := μ.map (fun ω => (X ω, Y ω))

/-- The product of the laws of `X` and `Y`. -/
noncomputable def prodLaw (μ : Measure Ω) (X Y : Ω → ℝ) : Measure (ℝ × ℝ) := (μ.map X).prod (μ.map Y)

/-- Condition (3). -/
def Abs3 (μ : Measure Ω) (X Y : Ω → ℝ) : Prop := joint μ X Y ≪ prodLaw μ X Y

/-- Condition (4). -/
def Abs4 (μ : Measure Ω) (X Y : Ω → ℝ) : Prop := prodLaw μ X Y ≪ joint μ X Y

/-- `X` takes countably many values almost surely. -/
def Discrete (μ : Measure Ω) (X : Ω → ℝ) : Prop := ∃ C : Set ℝ, C.Countable ∧ ∀ᵐ ω ∂μ, X ω ∈ C

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ), Measurable X → Measurable Y →
    (Discrete μ X ∨ Discrete μ Y → Abs3 μ X Y) ∧
    (Discrete μ X → Discrete μ Y →
      ((Abs3 μ X Y ∧ Abs4 μ X Y) ↔
        ∀ a b : ℝ, μ {ω | X ω = a} ≠ 0 → μ {ω | Y ω = b} ≠ 0 → μ {ω | X ω = a ∧ Y ω = b} ≠ 0)) ∧
    (Abs3 μ X X ↔ Discrete μ X) ∧
    (Abs4 μ X X ↔ IndepFun X X μ) ∧
    (Abs4 μ X X ↔ ∃ c : ℝ, ∀ᵐ ω ∂μ, X ω = c) := by sorry

end OMA.S_mo_141123_c2
