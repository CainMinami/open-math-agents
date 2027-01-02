-- corrects: mo-290345
import Mathlib

/-! # How big may the maximum set of entire function be?
https://mathoverflow.net/questions/290345/how-big-may-the-maximum-set-of-entire-function-be

In complex dimension n+1, the n-dimensional Hausdorff measure on the
distinguished boundary admits no uniform bound even at a fixed positive
radius. A single nonmonomial for each N works at every positive radius. At zero the skeleton collapses to a point.
Option (Fin n) indexes one distinguished coordinate and n further ones.
The metric is the ambient sup metric. -/

namespace OMA.S_mo_290345_c2
open MeasureTheory

abbrev Point (n : ℕ) := Option (Fin n) → ℂ

def maximumSet {n : ℕ} (f : Point n → ℂ) (r : ℝ) : Set (Point n) :=
  {z | (∀ i, ‖z i‖ = r) ∧ ∀ w : Point n, (∀ i, ‖w i‖ ≤ r) → ‖f w‖ ≤ ‖f z‖}

def IsMonomial {n : ℕ} (f : Point n → ℂ) : Prop :=
  ∃ (c : ℂ) (k : Option (Fin n) → ℕ), ∀ z, f z = c * ∏ i, z i ^ k i

theorem main : ∀ n N : ℕ, 0 < N → ∃ f : Point n → ℂ,
    Differentiable ℂ f ∧ ¬ IsMonomial f ∧
    maximumSet f 0 = {0} ∧
    ∀ r : ℝ, 0 < r → (N : ENNReal) * (ENNReal.ofReal r) ^ n ≤
      μH[(n : ℝ)] (maximumSet f r) := by sorry

end OMA.S_mo_290345_c2
