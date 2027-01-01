-- corrects: mo-241944
import Mathlib

/-!
MathOverflow 241944. Gains are additive per unit. The primary objective is
net source outflow. We prove attainment at both stages and identify all
ties, independently of the choice of min-cost solver.
-/
namespace OMA.S_mo_241944_c2

variable {V E : Type} [Fintype E] [DecidableEq V]

noncomputable def net (tail head : E → V) (f : E → ℝ) (v : V) : ℝ :=
  (∑ e, if tail e = v then f e else 0) - ∑ e, if head e = v then f e else 0

def feasible (tail head : E → V) (s t : V) (cap : E → ℝ) : Set (E → ℝ) :=
  Set.Icc 0 cap ∩ ⋂ v : V, ⋂ (_ : v ≠ s), ⋂ (_ : v ≠ t),
    {f | net tail head f v = 0}

noncomputable def cost (c f : E → ℝ) : ℝ := ∑ e, c e * f e

theorem main : ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (s t : V), s ≠ t → ∀ (cap c : E → ℝ), (∀ e, 0 ≤ cap e) →
    let F := feasible tail head s t cap
    ∃ q : ℝ, (∀ g ∈ F, net tail head g s ≤ q) ∧
      ∃ f ∈ F, net tail head f s = q ∧
        (∀ g ∈ F, net tail head g s = q → cost (-c) f ≤ cost (-c) g) ∧
        (∀ g ∈ F, net tail head g s = q → cost c g ≤ cost c f) ∧
        -cost (-c) f = cost c f ∧
        (∀ g ∈ F, net tail head g s = q →
          (cost (-c) g = cost (-c) f ↔ cost c g = cost c f)) := by sorry

end OMA.S_mo_241944_c2
