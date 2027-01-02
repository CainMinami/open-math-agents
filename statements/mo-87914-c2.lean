-- corrects: mo-87914
import Mathlib

/-!
# Solvability of the nonlinear Hilbert transform equation

Source https://mathoverflow.net/questions/87914

We ask whether one can always solve the equation for the data in the question,
even if the given function is nonnegative. We also give a solvability criterion
for all essentially compactly supported data. Equalities are almost everywhere
with respect to Lebesgue measure. Square integrability of a measurable solution
is forced by the equation. The principal value uses symmetric deletion at x,
with the normalization factor π moved to the right side of the limit.
-/

open MeasureTheory Filter Topology

namespace OMA.S_mo_87914_c2

def Solvable (f : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, Function.Even g ∧ MemLp g 2 volume ∧
    ∀ᵐ x ∂volume, ∃ h : ℝ,
      Tendsto (fun ε : ℝ => ∫ y in {y : ℝ | ε ≤ |x - y|}, g y / (x - y))
        (𝓝[>] 0) (𝓝 (Real.pi * h)) ∧
      f x = g x ^ 2 + h ^ 2

theorem main :
    (¬ ∀ f : ℝ → ℝ, Function.Even f → Integrable f → (∀ x, 0 ≤ f x) → Solvable f) ∧
    (∀ f : ℝ → ℝ, Function.Even f → Integrable f →
      (∃ R : ℝ, 0 < R ∧ ∀ᵐ x ∂volume, R < |x| → f x = 0) →
      (Solvable f ↔ ∀ᵐ x ∂volume, f x = 0)) := by sorry

end OMA.S_mo_87914_c2
