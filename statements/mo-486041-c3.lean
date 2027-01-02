-- corrects: mo-486041-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/486041

The joint law of the capped Brownian exit time and exit position is weakly
continuous in the interior starting point. This is expressed by bounded
continuous tests on the exit boundary with its initial edge removed.
The real expectation for arbitrary continuous tests is a different assertion:
the unbounded payoff from `mo-486041-c2` need not be integrable.
-/

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_486041_c3

noncomputable section

abbrev W := C(ℝ, ℝ)

instance : MeasurableSpace W := borel W
instance : BorelSpace W := ⟨rfl⟩

def exitTime (T R : ℝ) (w : W) : ℝ :=
  sInf (insert T {t : ℝ | 0 ≤ t ∧ |w t| = R})

def exitPair (T R : ℝ) (w : W) : ℝ × ℝ :=
  (exitTime T R w, w (exitTime T R w))

def boundary (T R : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.1 ≤ T ∧ |z.2| ≤ R ∧ (z.1 = T ∨ |z.2| = R)}

theorem main :
    ∀ (P : ℝ → Measure W) [∀ x, IsProbabilityMeasure (P x)],
    (∀ x, IsBrownianReal (fun (t : ℝ≥0) (w : W) => w t - x) (P x)) →
    (∀ T R : ℝ, 0 < T → 0 < R →
      (∀ x ∈ Ioo (-R) R, ∀ᵐ w ∂P x, exitPair T R w ∈ boundary T R) ∧
      ∀ u : ℝ × ℝ → ℝ, ContinuousOn u (boundary T R) →
        (∃ M : ℝ, ∀ z ∈ boundary T R, |u z| ≤ M) →
        (∀ x ∈ Ioo (-R) R, Integrable (fun w => u (exitPair T R w)) (P x)) ∧
        ContinuousOn (fun x => ∫ w, u (exitPair T R w) ∂P x) (Ioo (-R) R)) ∧
    (∃ u : ℝ × ℝ → ℝ, ContinuousOn u (boundary 1 1) ∧
      ¬ Integrable (fun w => u (exitPair 1 1 w)) (P 0)) := by
  sorry

end

end OMA.S_mo_486041_c3
