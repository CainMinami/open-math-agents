-- corrects: mo-510329
import Mathlib

/-!
MathOverflow 510329, in the generality of presheaves on any small category.
The coend is indexed by maps from representables. For a fixed functor one
may instead use any presentation of a larger presheaf admitting K as a
retract. The second criterion identifies the class common to all functors.
-/
namespace OMA.S_mo_510329_c2

open CategoryTheory CategoryTheory.Limits

/-- Invertibility of the canonical coend comparison at K. -/
def ExactAt {A : Type} [SmallCategory A] {C : Type 1} [Category.{0} C]
    [HasColimits C] (F : (Aᵒᵖ ⥤ Type) ⥤ C) (K : Aᵒᵖ ⥤ Type) : Prop :=
  IsIso (colimit.desc _ (F.mapCocone (Presheaf.tautologicalCocone K)))

theorem main :
    ∀ (A : Type) [SmallCategory A] (K : Aᵒᵖ ⥤ Type),
      (∀ (C : Type 1) [Category.{0} C] [HasColimits C] (F : (Aᵒᵖ ⥤ Type) ⥤ C),
        ExactAt F K ↔
          ∃ (J : Type) (inst : SmallCategory J) (D : J ⥤ A) (c : Cocone (D ⋙ yoneda)),
            Nonempty (IsColimit c) ∧ Nonempty (IsColimit (F.mapCocone c)) ∧
              Nonempty (Retract K c.pt)) ∧
      ((∀ (C : Type 1) [Category.{0} C] [HasColimits C] (F : (Aᵒᵖ ⥤ Type) ⥤ C),
          ExactAt F K) ↔ ∃ a : A, Nonempty (Retract K (yoneda.obj a))) := by sorry

end OMA.S_mo_510329_c2
