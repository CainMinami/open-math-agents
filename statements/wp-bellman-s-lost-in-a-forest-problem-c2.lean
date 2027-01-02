-- corrects: wp-bellman-s-lost-in-a-forest-problem
import Mathlib

/-!
Bellman's lost-in-a-forest problem, https://en.wikipedia.org/wiki/Bellman%27s_lost-in-a-forest_problem
The problem itself stays open (for general forests); this is a partial answer: it settles one forest,
the closed unit disk, where the shortest escape path has length exactly 2 (the diameter). This case
is standard. `main` proves: the straight segment of length 2 is an escape path, and every escape
path has length at least 2. Other forests (the strip, triangles, general regions) are not covered.
Modelling: a path is any map γ : ℝ → ℝ² used on [0, 1], starting at γ 0; its length is its
variation `eVariationOn γ [0, 1]`. γ is an escape path if every congruent copy φ ∘ γ, with φ an
isometry of the plane (rotations, translations and reflections), whose starting point lies in the
disk meets the unit circle. The parent only gave a three-point upper bound for the strip.
Credit: @pankajarm
-/

namespace OMA.S_wp_bellman_s_lost_in_a_forest_problem_c2

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every congruent copy of `γ` starting in the closed unit disk meets the unit circle. -/
def IsEscapePath (γ : ℝ → Plane) : Prop :=
  ∀ φ : Plane ≃ᵢ Plane, φ (γ 0) ∈ Metric.closedBall 0 1 →
    ∃ t ∈ Set.Icc (0 : ℝ) 1, φ (γ t) ∈ Metric.sphere 0 1

theorem main :
    (∃ γ : ℝ → Plane, Continuous γ ∧ IsEscapePath γ ∧ eVariationOn γ (Set.Icc 0 1) = 2) ∧
    (∀ γ : ℝ → Plane, IsEscapePath γ → 2 ≤ eVariationOn γ (Set.Icc 0 1)) := by sorry

end OMA.S_wp_bellman_s_lost_in_a_forest_problem_c2
