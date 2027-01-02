-- corrects: mo-380342
import Mathlib

/-!
The Lipschitz-domain question in https://mathoverflow.net/questions/380342.
We use dimension n + 1 and allow any boundary locally flattened by ambient
bi-Lipschitz changes of coordinates. This includes Lipschitz graphs:
after rigid motion, extend the scalar graph function g by Lipschitz extension
and use (u,t) ↦ (u,t - g(u)), with inverse (u,s) ↦ (u,s + g(u)).
The horizontal coordinates use the equivalent sup norm.
-/

namespace OMA.S_mo_380342_c2

open MeasureTheory Metric
open scoped NNReal ENNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev Model (n : ℕ) := (Fin n → ℝ) × ℝ

def HasLipschitzCharts {n : ℕ} (Ω : Set (Space n)) : Prop :=
  ∀ p ∈ frontier Ω, ∃ (e : Space n ≃ Model n) (K L : ℝ≥0) (U : Set (Space n)),
    LipschitzWith K e ∧ LipschitzWith L e.symm ∧ IsOpen U ∧ p ∈ U ∧
    ∀ x ∈ U, (x ∈ frontier Ω ↔ (e x).2 = 0) ∧ (x ∈ Ω ↔ 0 < (e x).2)

theorem main : ∀ (n : ℕ) (Ω : Set (Space n)), IsOpen Ω → IsConnected Ω →
    Bornology.IsBounded Ω → HasLipschitzCharts Ω →
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      μH[(↑(n + 1) : ℝ)] (Ω ∩ thickening r (frontier Ω)) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal r * μH[(n : ℝ)] (frontier Ω) := by sorry

end OMA.S_mo_380342_c2
