-- corrects: mo-114867
import Mathlib

open Set

namespace OMA.S_mo_114867_c2

/-! 除单点集外，每个非空相对开集删去任意一点后，在原空间中的闭包仍恰为 A。 -/
theorem main : ∀ {X : Type} [TopologicalSpace X] [T1Space X] (A : Set X),
    IsClosed A → (IsIrreducible A ↔
      (∃ x : X, A = {x}) ∨
      (A.Nonempty ∧ ∀ U : Set X, IsOpen U → (A ∩ U).Nonempty →
        ∀ x : X, closure ((A ∩ U) ∩ ({x} : Set X)ᶜ) = A)) := by
  sorry

end OMA.S_mo_114867_c2
