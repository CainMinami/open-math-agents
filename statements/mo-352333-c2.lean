-- corrects: mo-352333
import Mathlib

/-!
MathOverflow 352333, Questions 1 and 2 (settled in the comments).
https://mathoverflow.net/questions/352333

For D = Scheme and J = 𝟭 _, these are all scheme tests over the base.
For J = Scheme.Spec on CommRingCatᵒᵖ they are affine tests, so presheaves
are covariant on algebras. In particular the points of Spec A use maps
A → B on a test algebra B. The displayed universal property is that of
the presheaf left Kan extension, including against nonrepresentable targets.
-/

open CategoryTheory AlgebraicGeometry Opposite

namespace OMA.S_mo_352333_c2

variable {D : Type 1} [Category.{0} D] (J : D ⥤ Scheme.{0})
  {S R X : Scheme.{0}}

def points (p : X ⟶ S) : (CostructuredArrow J S)ᵒᵖ ⥤ Type where
  obj T := { x : J.obj T.unop.left ⟶ X // x ≫ p = T.unop.hom }
  map g := ↾fun x => ⟨J.map g.unop.left ≫ x.val, by
    rw [Category.assoc, x.property, CostructuredArrow.w]⟩
  map_id T := by
    apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext
    change J.map (𝟙 _) ≫ x.val = x.val
    simp
  map_comp g h := by
    apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext
    change J.map (h.unop.left ≫ g.unop.left) ≫ x.val = _
    rw [J.map_comp, Category.assoc]
    rfl

def unitPoints (f : S ⟶ R) (p : X ⟶ S) :
    points J p ⟶ (CostructuredArrow.map (S := J) f).op ⋙ points J (p ≫ f) where
  app T := ↾fun x => ⟨x.val, by rw [← Category.assoc, x.property]; rfl⟩
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; rfl

theorem main : ∀ {D : Type 1} [Category.{0} D] (J : D ⥤ Scheme.{0})
    {S R X : Scheme.{0}} (f : S ⟶ R) (p : X ⟶ S)
    (P : (CostructuredArrow J R)ᵒᵖ ⥤ Type),
    Function.Bijective (fun β : points J (p ≫ f) ⟶ P =>
      unitPoints J f p ≫ Functor.whiskerLeft (CostructuredArrow.map f).op β) := by
  sorry

end OMA.S_mo_352333_c2
