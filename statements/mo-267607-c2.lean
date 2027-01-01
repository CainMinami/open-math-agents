-- corrects: mo-267607
import Mathlib

/-!
When is a 2D homogenous potential essentially self-adjoint? What about V(x, y) = x⁴ + y⁴ - λx²y²?
https://mathoverflow.net/questions/267607
Credit: @pankajarm

The parent is about the sign of the potential only; the operator does not occur in it. Here H = -Δ + V acts on the real
test functions on ℝ², with Mathlib's Laplacian. For every continuous V with V(tx) = t⁴V(x): H is symmetric, and H is
bounded below, i.e. ⟨Hφ, φ⟩ ≥ m⟨φ, φ⟩ for one constant m and all φ, if and only if V ≥ 0 everywhere. For the family in the
question this happens exactly for λ ≤ 2, so at λ = 2 the operator changes from nonnegative to unbounded below.
This is a partial answer: it gives the positivity condition on V that is equivalent to semiboundedness of H. It does not
decide whether H is essentially self-adjoint for λ > 2; unboundedness below alone does not exclude that.
-/

namespace OMA.S_mo_267607_c2

open MeasureTheory Laplacian

abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Smooth compactly supported functions. -/
def IsTest (φ : Plane → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ

/-- The Schrödinger operator `-Δ + V`. -/
noncomputable def H (V φ : Plane → ℝ) : Plane → ℝ := fun x => -(Δ φ) x + V x * φ x

/-- The `L²` inner product. -/
noncomputable def ip (φ ψ : Plane → ℝ) : ℝ := ∫ x, φ x * ψ x

/-- `-Δ + V` is bounded below on test functions. -/
def BoundedBelow (V : Plane → ℝ) : Prop := ∃ m : ℝ, ∀ φ, IsTest φ → m * ip φ φ ≤ ip (H V φ) φ

/-- The potential of the question. -/
def quartic (lam : ℝ) : Plane → ℝ := fun x => x 0 ^ 4 + x 1 ^ 4 - lam * x 0 ^ 2 * x 1 ^ 2

theorem main :
    (∀ V : Plane → ℝ, Continuous V → (∀ (t : ℝ) (x : Plane), V (t • x) = t ^ 4 * V x) →
      (∀ φ ψ, IsTest φ → IsTest ψ → ip (H V φ) ψ = ip φ (H V ψ)) ∧
      (BoundedBelow V ↔ ∀ x, 0 ≤ V x)) ∧
    ∀ lam : ℝ, (BoundedBelow (quartic lam) ↔ lam ≤ 2) ∧
      (lam ≤ 2 → ∀ φ, IsTest φ → 0 ≤ ip (H (quartic lam) φ) φ) := by sorry

end OMA.S_mo_267607_c2
