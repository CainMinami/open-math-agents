-- corrects: mo-507285
import Mathlib

/-! https://mathoverflow.net/questions/507285

Every small additive category embeds fully faithfully and additively into
finitely generated projective modules over one ring. Its essential image
is closed under direct summands exactly when all idempotents split.
-/

namespace OMA.S_mo_507285_c2

open CategoryTheory CategoryTheory.Limits

theorem main : ∀ (C : Type) [SmallCategory C] [Preadditive C] [HasFiniteBiproducts C],
    ∃ (R : Type) (_ : Ring R) (E : C ⥤ ModuleCat.{0} R),
      E.Additive ∧ E.Full ∧ E.Faithful ∧
      (∀ X, Module.Finite R (E.obj X) ∧ Module.Projective R (E.obj X)) ∧
      (IsIdempotentComplete C ↔
        ∀ (X : C) (M : ModuleCat.{0} R) (i : M ⟶ E.obj X) (p : E.obj X ⟶ M),
          i ≫ p = 𝟙 M → ∃ Y, Nonempty (E.obj Y ≅ M)) := by sorry

end OMA.S_mo_507285_c2
