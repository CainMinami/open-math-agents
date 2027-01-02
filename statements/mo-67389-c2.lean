-- corrects: mo-67389
import Mathlib

/-!
On locally-reflective subcategories (MathOverflow 67389).

Write p_c for the projection C/c → C.  A presheaf on C/c describes a
family over the representable y(c), with total presheaf (p_c)₊ X,
where ₊ denotes left Kan extension on presheaves.  We compute the
global i₊ on all such families, naturally in X.  First reindex the
family along the slice reflector, then take its total presheaf.
This reindexing is itself fully faithful and left adjoint to slice
restriction. No terminal object or global full faithfulness is assumed.
-/

namespace OMA.S_mo_67389_c2
open CategoryTheory

abbrev restrict {C D : Type} [SmallCategory C] [SmallCategory D] (i : C ⥤ D) :=
  (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type)).obj i.op

noncomputable abbrev push {C D : Type} [SmallCategory C] [SmallCategory D] (i : C ⥤ D) :=
  i.op.lan (H := Type)

theorem main : ∀ (C D : Type) [SmallCategory C] [SmallCategory D] (i : C ⥤ D),
    (∀ c, (Over.post (X := c) i).Full ∧ (Over.post (X := c) i).Faithful ∧
      (Over.post (X := c) i).IsRightAdjoint) →
    ∀ c : C, ∃ L : Over (i.obj c) ⥤ Over c,
      Nonempty (L ⊣ Over.post i) ∧
      Nonempty (restrict L ⊣ restrict (Over.post (X := c) i)) ∧
      (restrict L).Full ∧ (restrict L).Faithful ∧
      Nonempty (push (Over.forget c) ⋙ push i ≅
        restrict L ⋙ push (Over.forget (i.obj c))) := by sorry

end OMA.S_mo_67389_c2
