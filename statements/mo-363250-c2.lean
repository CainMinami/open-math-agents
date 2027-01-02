-- corrects: mo-363250
import Mathlib

/-!
MathOverflow 363250 asks for a technique applicable to some families of bodies.
For any norm, allow arbitrary symmetric measurable bodies inside the outer ball
containing its entire outer shell but missing an intermediate sphere.
The shell receives a nonzero lattice point even though every symmetric convex
subset falls strictly below the Minkowski threshold.
-/

namespace OMA.S_mo_363250_c2

open MeasureTheory Metric

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (L : AddSubgroup E) [Countable L]
    (F S : Set E) (a R : ℝ), IsAddFundamentalDomain L F μ →
    MeasurableSet S → (∀ x ∈ S, -x ∈ S) → 0 < a → 2 * a ≤ R →
    S ⊆ closedBall 0 R → (∀ x : E, a ≤ ‖x‖ → ‖x‖ ≤ R → x ∈ S) →
    (∀ x ∈ S, ‖x‖ ≠ a / 2) →
    μ (closedBall (0 : E) (a / 2)) < μ F * 2 ^ Module.finrank ℝ E →
    μ F * 2 ^ Module.finrank ℝ E < μ S →
    (∃ x : L, x ≠ 0 ∧ (x : E) ∈ S ∧ a ≤ ‖(x : E)‖) ∧
    (∀ C ⊆ S, (∀ x ∈ C, -x ∈ C) → Convex ℝ C →
      μ C < μ F * 2 ^ Module.finrank ℝ E) ∧ ¬ Convex ℝ S := by sorry

end OMA.S_mo_363250_c2
