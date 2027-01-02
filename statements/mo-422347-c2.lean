-- corrects: mo-422347
import Mathlib

/-!
Continuous Szpilrajn extension, https://mathoverflow.net/questions/422347

We ask the general question on nonempty topological spaces, taking continuity
of a preorder to mean that its graph is closed in the product topology.
An extension must preserve both weak and strict comparisons.
-/
namespace OMA.S_mo_422347_c2

theorem main : ∀ (X : Type) [Nonempty X] [TopologicalSpace X] [Preorder X],
    IsClosed {p : X × X | p.1 ≤ p.2} →
    ∃ s : X → X → Prop, IsPreorder X s ∧ (∀ x y, s x y ∨ s y x) ∧
      (∀ x y : X, x ≤ y → s x y) ∧ (∀ x y : X, x < y → ¬ s y x) ∧
      IsClosed {p : X × X | s p.1 p.2} := by sorry

end OMA.S_mo_422347_c2
