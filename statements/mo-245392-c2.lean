-- corrects: mo-245392
import Mathlib

/-!
MathOverflow 245392. Can one always make the copresheaf category co-closed?
We allow any monoidal structure on the given category, so a negative answer
also excludes every variant of Day convolution. Co-closedness means that
tensoring on the left has a left adjoint, i.e. closure on the opposite.
-/
namespace OMA.S_mo_245392_c2

open CategoryTheory MonoidalCategory

theorem main :
    ∀ (C : Type) [SmallCategory C] [MonoidalCategory C] [SymmetricCategory C],
      (∀ X : C, (tensorLeft X).IsRightAdjoint) →
      ∃ _m : MonoidalCategory (C ⥤ Type),
        ∀ A : C ⥤ Type, (tensorLeft A).IsRightAdjoint := by sorry

end OMA.S_mo_245392_c2
