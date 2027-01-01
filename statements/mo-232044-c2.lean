-- corrects: mo-232044
import Mathlib

/-!
For the prescribed quasi-isomorphism in https://mathoverflow.net/questions/232044
the obstruction is the identity class of its acyclic cone in the homotopy
category. We use cohomological indexing by reversing the integer grading.
-/

open CategoryTheory

namespace OMA.S_mo_232044_c2

theorem main :
    ∀ (R : Type) [Ring R] (C D : CochainComplex (ModuleCat R) ℤ) (f : C ⟶ D),
      QuasiIso f →
      (CochainComplex.mappingCone f).Acyclic ∧
        ((∃ e : HomotopyEquiv C D, e.hom = f) ↔
          𝟙 ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj
            (CochainComplex.mappingCone f)) = 0) := by
  sorry

end OMA.S_mo_232044_c2
