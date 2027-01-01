-- corrects: mo-176276
import Mathlib

/-!
MathOverflow 176276, Louis, Edit2.
Every nonzero element of the ideal must be regular, including all nonzero
linear combinations of generators. The canonical multiplication map has
image the extended ideal, so injectivity is equivalent to the requested
isomorphism onto that ideal.
-/

namespace OMA.S_mo_176276_c2

open TensorProduct

theorem main :
    ∀ (A : Type) [CommRing A] (I : Ideal A), I.FG →
      (∀ a ∈ I, a ≠ 0 → a ∈ nonZeroDivisors A) →
      Function.Injective
        (LinearMap.mul' A (AdicCompletion I A) ∘ₗ
          LinearMap.rTensor (AdicCompletion I A)
            (Algebra.linearMap A (AdicCompletion I A) ∘ₗ I.subtype)) := by
  sorry

end OMA.S_mo_176276_c2
