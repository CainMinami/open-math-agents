-- corrects: mo-466495
import Mathlib

/-!
# Weighted limits and co-Yoneda
https://mathoverflow.net/questions/466495

See Emily Riehl, *Categorical Homotopy Theory*, §7.1, equation (7.1.8),
and Example 7.2.7. For a covariant weight the diagram of corepresentables
runs over the opposite of its category of elements. Restricting along the
colimit legs and applying co-Yoneda gives ordinary cones over the category
of elements itself.
-/

namespace OMA.S_mo_466495_c2

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

variable {C : Type u} [Category.{u} C] {D : Type v} [Category.{u} D]

/-- The leg at (c,w) is the map C(c,-) → W classified by w. -/
def weightCocone (W : C ⥤ Type u) :
    Cocone ((CategoryOfElements.π W).op ⋙ coyoneda) where
  pt := W
  ι.app p := coyonedaEquiv.symm p.unop.snd
  ι.naturality p q f := by
    change coyoneda.map f.unop.val.op ≫ coyonedaEquiv.symm q.unop.snd =
      coyonedaEquiv.symm p.unop.snd ≫ 𝟙 W
    rw [Category.comp_id, ← coyonedaEquiv_symm_map, f.unop.property]

/-- At X this is Nat(W, D(X,F(-))), contravariant in X. -/
def weightedCones (W : C ⥤ Type u) (F : C ⥤ D) : Dᵒᵖ ⥤ Type u :=
  coyoneda ⋙ (Functor.whiskeringLeft C D (Type u)).obj F ⋙ coyoneda.obj (op W)

/-- The canonical density presentation of W induces an isomorphism of cone
presheaves. A representation carrying the identity to α corresponds exactly
to a limiting cone with the associated projections over the elements of W. -/
theorem main : ∀ {C : Type u} [Category.{u} C] {D : Type v} [Category.{u} D]
    (W : C ⥤ Type u) (F : C ⥤ D),
    Nonempty (IsColimit (weightCocone W)) ∧
    ∃ e : weightedCones W F ≅ (CategoryOfElements.π W ⋙ F).cones,
      (∀ (X : D) (α : W ⟶ F ⋙ coyoneda.obj (op X)) (p : W.Elements),
        (e.hom.app (op X) α).app p =
          coyonedaEquiv ((weightCocone W).ι.app (op p) ≫ α)) ∧
      ∀ (L : D) (α : W ⟶ F ⋙ coyoneda.obj (op L)),
        (∃ r : yoneda.obj L ≅ weightedCones W F, r.hom.app (op L) (𝟙 L) = α) ↔
          Nonempty (IsLimit (Cone.mk L (e.hom.app (op L) α))) := by sorry

end OMA.S_mo_466495_c2
