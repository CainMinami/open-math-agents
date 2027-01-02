-- corrects: mo-54048
import Mathlib

/-!
MathOverflow 54048, Alex R. The proposed abundance of independent partners
does not imply uniqueness. Even requiring the same fair partner for every
event under both laws permits disagreement within a single null-set class.
-/
namespace OMA.S_mo_54048_c2
open MeasureTheory

def feasible {Ω : Type} [MeasurableSpace Ω] (C : Set (Set Ω × Set Ω))
    (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ p ∈ C, P (p.1 ∩ p.2) = P p.1 * P p.2) ∧
  ∀ A, MeasurableSet A → 0 < P A →
    ∃ B, MeasurableSet B ∧ (A, B) ∈ C ∧ 0 < P B ∧ P B < 1

theorem main : ∃ (C : Set (Set ℝ × Set ℝ)) (P Q : Measure ℝ),
    (∀ p ∈ C, MeasurableSet p.1 ∧ MeasurableSet p.2) ∧
    feasible C P ∧ feasible C Q ∧
    (∀ A, MeasurableSet A → ∃ B, (A, B) ∈ C ∧ P B = 1 / 2 ∧ Q B = 1 / 2) ∧
    (∀ A, P A = 0 ↔ Q A = 0) ∧
    (∃ A, MeasurableSet A ∧ P A ≠ Q A) := by sorry

end OMA.S_mo_54048_c2
