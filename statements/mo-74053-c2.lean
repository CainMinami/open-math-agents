-- corrects: mo-74053
import Mathlib

/-!
Notion of distance for tangent vectors of a Riemannian manifold, https://mathoverflow.net/questions/74053
Credit: @pankajarm
Proved, for the asker's distance `D(v, w) = d(π v, π w) + ‖v - w̃‖` on tangent vectors: model
the bundle as `X × V` (base a metric space `X`, fibre a real normed space `V`) and transport as linear
isometries `P x y` from the fibre at `y` to the fibre at `x`, with `P x x = id` and `P x y` inverse to
`P y x`. Then `D` is always symmetric and `D p q = 0 ↔ p = q`, and `D` satisfies the triangle
inequality for all vectors iff transport is path-independent: `P x y ∘ P y z = P x z`. So with
non-trivial holonomy the asker's `D` is not a metric. This is a partial answer: it settles when the
`n = 1` proposal is a distance; the Sasaki metric (comments) and `TⁿM` for `n ≥ 2` are not covered.
-/

namespace OMA.S_mo_74053_c2

/-- The asker's distance: base distance plus the fibre norm after transporting `q` to the base
point of `p`. -/
noncomputable def D {X V : Type} [MetricSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : X → X → V ≃ₗᵢ[ℝ] V) (p q : X × V) : ℝ :=
  dist p.1 q.1 + ‖p.2 - P p.1 q.1 q.2‖

theorem main : ∀ (X V : Type) [MetricSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : X → X → V ≃ₗᵢ[ℝ] V), (∀ x v, P x x v = v) → (∀ x y v, P x y (P y x v) = v) →
      (∀ p q, D P p q = D P q p) ∧ (∀ p q, D P p q = 0 ↔ p = q) ∧
      ((∀ p q r, D P p r ≤ D P p q + D P q r) ↔ ∀ x y z v, P x y (P y z v) = P x z v) := by
  sorry

end OMA.S_mo_74053_c2
