-- corrects: mo-220857
import Mathlib

/-!
# Closest K non-overlapping equal-radius balls
https://mathoverflow.net/questions/220857

An alternative additive formulation of the bottleneck objective.
Use the strict overlap convention in the question, allowing tangency.
Rank each center by the number of strictly closer centers in the whole input.
Minimize the sum of exponential rank costs over feasible K-subsets.
The strict comparison guarantees that even ties in total cost are safe.
-/

namespace OMA.S_mo_220857_c2
open scoped NNReal

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n N : ℕ}

def feasible (c : Fin N → Point n) (r : ℝ≥0) (K : ℕ) (s : Finset (Fin N)) : Prop :=
  s.card = K ∧ (↑s : Set (Fin N)).Pairwise (fun i j =>
    Disjoint (Metric.ball (c i) (r : ℝ)) (Metric.ball (c j) (r : ℝ)))

noncomputable def reach (c : Fin N → Point n) (p : Point n) (s : Finset (Fin N)) : ℝ≥0 :=
  s.sup (fun i => nndist (c i) p)

noncomputable def level (c : Fin N → Point n) (p : Point n) (i : Fin N) : ℕ :=
  (Finset.univ.filter (fun j => nndist (c j) p < nndist (c i) p)).card

noncomputable def cost (c : Fin N → Point n) (p : Point n) (s : Finset (Fin N)) : ℕ :=
  ∑ i ∈ s, (N + 1) ^ level c p i

theorem main :
    ∀ (n N K : ℕ) (c : Fin N → Point n) (p : Point n) (r : ℝ≥0),
      (∀ s t : Finset (Fin N), reach c p s < reach c p t → cost c p s < cost c p t) ∧
      ((∃ s, feasible c r K s) ↔ ∃ s, feasible c r K s ∧
        ∀ t, feasible c r K t → cost c p s ≤ cost c p t) ∧
      (∀ s, feasible c r K s → (∀ t, feasible c r K t → cost c p s ≤ cost c p t) →
        ∀ t, feasible c r K t → reach c p s ≤ reach c p t) := by sorry

end OMA.S_mo_220857_c2
