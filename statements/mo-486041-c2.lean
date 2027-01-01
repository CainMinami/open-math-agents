-- corrects: mo-486041
import Mathlib

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_486041_c2
noncomputable section

abbrev W := C(ℝ, ℝ)

instance : MeasurableSpace W := borel W
instance : BorelSpace W := ⟨rfl⟩

def exitTime (T R : ℝ) (w : W) : ℝ :=
  sInf (insert T {t : ℝ | 0 ≤ t ∧ |w t| = R})

def payoff (T R : ℝ) (u : ℝ × ℝ → ℝ) (w : W) : ℝ :=
  u (exitTime T R w, w (exitTime T R w))

/-- The parabolic boundary with the entire initial edge removed. -/
def boundary (T R : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.1 ≤ T ∧ |z.2| ≤ R ∧ (z.1 = T ∨ |z.2| = R)}

/-!
The question about real-valued expectations has a negative answer for every
canonical Brownian family. Finiteness is explicit because Lean's Bochner
integral returns zero for a nonintegrable function. Weak continuity tests
only bounded continuous functions and is a distinct question.
-/
theorem main :
    ∀ (P : ℝ → Measure W) [∀ x, IsProbabilityMeasure (P x)],
    (∀ x, IsBrownianReal (fun (t : ℝ≥0) (w : W) => w t - x) (P x)) →
    ¬ (∀ T R : ℝ, 0 < T → 0 < R → ∀ u : ℝ × ℝ → ℝ,
      ContinuousOn u (boundary T R) →
      (∀ x ∈ Ioo (-R) R, Integrable (payoff T R u) (P x)) ∧
      ContinuousOn (fun x => ∫ w, payoff T R u w ∂P x) (Ioo (-R) R)) := by
  sorry

end
end OMA.S_mo_486041_c2
