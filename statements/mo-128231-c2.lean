-- corrects: mo-128231
import Mathlib

/-!
Is the connected sum of knots an isometry?, https://mathoverflow.net/questions/128231
Credit: @pankajarm
Abstract model of the Gordian metric: `X` is a commutative monoid (connected sum) carrying a
crossing-change relation `R` that is invariant under connected sum, and the Gordian distance is
the graph distance of the graph whose edges are the crossing changes. For a connected such graph
`main` proves the inequality the asker states, that `φ_K = (· * K)` is distance non-increasing,
and deduces subadditivity `d (K₁ # K₂) (L₁ # L₂) ≤ d K₁ L₁ + d K₂ L₂`.
Background result: it is the easy direction only. Whether `φ_K` is an isometry, the question
itself, is not covered and is open (Misha's comment: even additivity of the crossing number is
open); no knot theory is formalized here, only the monoid-with-moves model.
-/

namespace OMA.S_mo_128231_c2

/-- The Gordian graph of a crossing-change relation `R` on `X`. -/
def gordian (X : Type) [CommMonoid X] (R : X → X → Prop) : SimpleGraph X where
  Adj x y := x ≠ y ∧ (R x y ∨ R y x)
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    intro x h
    exact h.1 rfl

theorem main : ∀ (X : Type) [CommMonoid X] (R : X → X → Prop),
    (∀ x y k : X, R x y → R (x * k) (y * k)) → (gordian X R).Connected →
    (∀ k x y : X, (gordian X R).dist (x * k) (y * k) ≤ (gordian X R).dist x y) ∧
    (∀ x₁ x₂ y₁ y₂ : X, (gordian X R).dist (x₁ * x₂) (y₁ * y₂) ≤
      (gordian X R).dist x₁ y₁ + (gordian X R).dist x₂ y₂) := by sorry

end OMA.S_mo_128231_c2
