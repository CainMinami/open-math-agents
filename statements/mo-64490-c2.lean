-- corrects: mo-64490
import Mathlib

/-!
MathOverflow 64490 asks for precise conditions on the indexing category.
The right side tests C alone. For each target A, take equivalence relations
on arrows into A preserved by precomposition. If t and t ≫ f generate the
same principal left ideal modulo these relations for every t into A, then
f must be equivalent to the identity. Only quotients of single representables
are needed to detect failure.
-/
open CategoryTheory
namespace OMA.S_mo_64490_c2

/-- The presheaf of sieves, i.e. the subobject classifier. -/
def omega (C : Type) [SmallCategory C] : Cᵒᵖ ⥤ Type where
  obj X := Sieve X.unop
  map f := TypeCat.ofHom (fun S => S.pullback f.unop)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro S
    exact Sieve.pullback_id
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro S
    exact Sieve.pullback_comp S

/-- A left congruence on the arrows with fixed codomain A. -/
structure Congruence {C : Type} [SmallCategory C] (A : C) where
  rel : ∀ B : C, Setoid (B ⟶ A)
  pre : ∀ {B D : C} {u v : B ⟶ A}, (rel B).r u v →
    ∀ t : D ⟶ B, (rel D).r (t ≫ u) (t ≫ v)

theorem main : ∀ (C : Type) [SmallCategory C],
    (∀ (X Y : Cᵒᵖ ⥤ Type) (α β : X ⟶ Y), α ≠ β →
      ∃ s : Y ⟶ omega C, α ≫ s ≠ β ≫ s) ↔
    (∀ (A : C) (R : Congruence A) (f : A ⟶ A),
      (∀ (B : C) (t : B ⟶ A),
        (∃ p : B ⟶ B, (R.rel B).r (p ≫ t) (t ≫ f)) ∧
        (∃ q : B ⟶ B, (R.rel B).r (q ≫ (t ≫ f)) t)) →
      (R.rel A).r (𝟙 A) f) := by sorry

end OMA.S_mo_64490_c2
