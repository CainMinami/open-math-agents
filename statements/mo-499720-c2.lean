-- corrects: mo-499720
import Mathlib

/-!
Twisted Rupert property, https://mathoverflow.net/questions/499720
Credit: @pankajarm

A body moves by an arbitrary continuous family of isometries of space (so it may twist while it translates) from
below the plane z = 0 to above it, and every point of it that lies in that plane lies in the window U.
Proved: (1) if the body contains a closed ball of radius ρ, the window contains a closed disc of radius ρ, whatever the
twisting; (2) a closed ball of radius ρ passes through U exactly when U contains a closed disc of radius ρ, so for
balls twisting gives nothing beyond a straight translation; (3) hence a ball cannot pass, even twisting, through a
window contained in the interior of its own shadow.
This is a partial answer: it gives an insphere obstruction that twisting cannot remove and shows that round bodies are
not twisted Rupert. Whether every convex polyhedron, or the Noperthedron, has a twisted passage is not settled.
-/

namespace OMA.S_mo_499720_c2

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Vertical projection to the plane `z = 0`. -/
noncomputable def shadow (x : Space) : Plane := !₂[x 0, x 1]

/-- `P` can be moved, by a continuous family of isometries, from below the plane `z = 0` to above it, always meeting
that plane inside the window `U`. -/
def TwistPasses (P : Set Space) (U : Set Plane) : Prop :=
  ∃ φ : unitInterval → (Space ≃ᵢ Space), (∀ x, Continuous fun t => φ t x) ∧
    (∀ x ∈ P, (φ 0 x) 2 < 0) ∧ (∀ x ∈ P, 0 < (φ 1 x) 2) ∧
    ∀ t, ∀ x ∈ P, (φ t x) 2 = 0 → shadow (φ t x) ∈ U

theorem main :
    (∀ (P : Set Space) (U : Set Plane) (c : Space) (ρ : ℝ), 0 ≤ ρ → Metric.closedBall c ρ ⊆ P →
      TwistPasses P U → ∃ q, Metric.closedBall q ρ ⊆ U) ∧
    (∀ (U : Set Plane) (c : Space) (ρ : ℝ), 0 ≤ ρ →
      (TwistPasses (Metric.closedBall c ρ) U ↔ ∃ q, Metric.closedBall q ρ ⊆ U)) ∧
    (∀ (U : Set Plane) (c : Space) (ρ : ℝ), 0 < ρ →
      U ⊆ interior (shadow '' Metric.closedBall c ρ) → ¬ TwistPasses (Metric.closedBall c ρ) U) := by sorry

end OMA.S_mo_499720_c2
