-- corrects: mo-327931
import Mathlib

namespace OMA.S_mo_327931_c2
open CategoryTheory Limits Opposite

abbrev V := ModuleCat.{0} ℚ

/-- In the opposite category, an injective resolution of the inverse system
is a projective resolution of its dual diagram. Taking limits and H¹
therefore means taking colimits and H₁ on the dual side and reversing back. -/
noncomputable def limOne {J : Type} [SmallCategory J]
    [HasProjectiveResolutions (Jᵒᵖ ⥤ V)] (F : J ⥤ Vᵒᵖ) : Vᵒᵖ :=
  op (((colim (J := Jᵒᵖ) (C := V)).leftDerived 1).obj F.leftOp)

/-- The arbitrary-cardinality realization assertion fails even for the
opposite of rational vector spaces, of global dimension zero. -/
theorem main :
    (∀ X : V, Projective X) ∧
    ∀ (J : Type) [SmallCategory J] [IsCofiltered J],
      ∃ _ : HasProjectiveResolutions (Jᵒᵖ ⥤ V),
        ∀ F : J ⥤ Vᵒᵖ, IsZero (limOne F) ∧
          ¬ Nonempty (limOne F ≅ op (ModuleCat.of ℚ ℚ)) := by sorry

end OMA.S_mo_327931_c2
