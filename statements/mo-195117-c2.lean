-- corrects: mo-195117
import Mathlib

/-! # The level set of convolution
https://mathoverflow.net/questions/195117
要求剖面非负、单调不增，并在正值范围内严格递减。
反例取半轴长为 1、d、d 的旋转椭球。
-/
namespace OMA.S_mo_195117_c2
open MeasureTheory
abbrev E := ℝ × ℝ × ℝ
noncomputable def Q (d : ℝ) (x : E) := x.1^2 + (x.2.1/d)^2 + (x.2.2/d)^2
def D (x y : E) := (x.1-y.1)^2 + (x.2.1-y.2.1)^2 + (x.2.2-y.2.2)^2
noncomputable def V (u : E → ℝ) (x : E) := ∫ y, u y / Real.sqrt (D x y)
def Admissible (d : ℝ) (f : ℝ → ℝ) (u : E → ℝ) : Prop :=
  0 < d ∧ 0 < f 0 ∧ (∀ s, 0 ≤ f s) ∧ Antitone f ∧
  (∀ s t, s < t → 0 < f s → f t < f s) ∧
  u = f ∘ Q d ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) u ∧ HasCompactSupport u ∧
  tsupport u ⊆ {x | Q d x < 1}

theorem main : ∃ d f u, Admissible d f u ∧
    (∃ x y, Q d x = Q d y ∧ V u x ≠ V u y) ∧
    ∃ t : ℝ, 0 < t ∧ ¬ Convex ℝ {x : E | t ≤ V u x} := by sorry
end OMA.S_mo_195117_c2
