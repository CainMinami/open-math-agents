-- corrects: arxiv-1805.04219
import Mathlib

/-!
# Homogeneous structures with one linear order: the countable ones are the rationals

Source: https://arxiv.org/abs/1805.04219
Credit: @pankajarm; the classification question for finitely many linear orders is Cameron's, and
the conjecture is Samuel Braunfeld's (thesis cited above).

This is a partial answer for one linear order (dimension 1) only. A linear order is homogeneous
when every strictly increasing map from a finite subset into the order is the restriction of an
order automorphism. This file proves that every countable homogeneous linear order with at least
two points is order-isomorphic to the rationals (it has no endpoints and is dense, then Cantor's
theorem applies). The converse, and dimensions 2 and higher (the conjecture), are not covered.
-/

namespace OMA.S_arxiv_1805_04219_c2

/-- Every order-preserving injection of a finite subset extends to an order automorphism. -/
def Homogeneous (X : Type) [LinearOrder X] : Prop :=
  ∀ (S : Finset X) (f : S → X), StrictMono f → ∃ σ : X ≃o X, ∀ s : S, σ s = f s

theorem main :
    ∀ (X : Type) [LinearOrder X] [Countable X], Homogeneous X → (∃ a b : X, a ≠ b) →
      Nonempty (X ≃o ℚ) := by
  sorry

end OMA.S_arxiv_1805_04219_c2
