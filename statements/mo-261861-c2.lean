-- corrects: mo-261861
import Mathlib

/-!
# Weighted lens space bundles
https://mathoverflow.net/questions/261861

The complex unit sphere below is the real sphere of dimension 2n+3.
For example, m = 5 and weights (1,2) give the bundle over L(5;1,2).
The coordinate criterion specifies the base up to homeomorphism since
a surjective covering is a quotient map.
-/
namespace OMA.S_mo_261861_c2

abbrev Sphere (n : ℕ) :=
  ↥(Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1)

theorem main : ∀ (n m : ℕ), 3 ≤ m →
    ∀ w : Fin (n + 2) → ℕ, (∀ i, Nat.Coprime (w i) m) →
    ∃ (B : Type) (_ : TopologicalSpace B) (p : Sphere n → B),
      IsCoveringMap p ∧ Function.Surjective p ∧
      (∀ b, Nat.card (p ⁻¹' {b}) = m) ∧
      ∀ x y, p x = p y ↔ ∃ ζ : rootsOfUnity m ℂ,
        ∀ i, x.val i = (ζ.val.val ^ w i) * y.val i := by sorry

end OMA.S_mo_261861_c2
