-- corrects: mo-307561
import Mathlib

/-!
MathOverflow 307561, https://mathoverflow.net/questions/307561

We take the question in the title, in the ordinary categorical setting.
The index is small. Objects of the categories range over Type 1 and
their homs over Type, so the category of small sets is included.

We describe the limit up to equivalence by its category of compatible
families. Transition along an arrow is witnessed by an isomorphism,
as appropriate for the (2,1)-categorical limit. The projections must
be morphisms of Pr^L. Only the arrows of the diagram are required to
preserve finitely presentable objects.
-/

open CategoryTheory

namespace OMA.S_mo_307561_c2

def IsFinitaryLeftAdjoint {A B : Type 1} [Category.{0} A] [Category.{0} B]
    (F : A ⥤ B) : Prop :=
  F.IsLeftAdjoint ∧
    ∀ X : A, IsFinitelyPresentable.{0} X → IsFinitelyPresentable.{0} (F.obj X)

variable {J : Type} [SmallCategory J] (D : J ⥤ Cat.{0, 1})

def IsDiagramInPrLOmega : Prop :=
  (∀ i : J, IsLocallyFinitelyPresentable.{0} (D.obj i)) ∧
    ∀ ⦃i j : J⦄ (f : i ⟶ j), IsFinitaryLeftAdjoint (D.map f).toFunctor

/-- Identity and composition laws for the comparison isomorphisms. -/
def Coherent (X : ∀ i, D.obj i)
    (e : ∀ {i j : J} (f : i ⟶ j), (D.map f).toFunctor.obj (X i) ≅ X j) : Prop :=
  (∀ i, (e (𝟙 i)).hom =
    eqToHom (congrArg (fun F : D.obj i ⟶ D.obj i => F.toFunctor.obj (X i)) (D.map_id i))) ∧
  ∀ ⦃i j k : J⦄ (f : i ⟶ j) (g : j ⟶ k),
    (e (f ≫ g)).hom =
      eqToHom (congrArg (fun F : D.obj i ⟶ D.obj k => F.toFunctor.obj (X i))
        (D.map_comp f g)) ≫ (D.map g).toFunctor.map (e f).hom ≫ (e g).hom

/-- The comparison functor to compatible families is fully faithful
and essentially surjective, and its projections are left adjoints. -/
def PresentsLimit (C : Type 1) [Category.{0} C] : Prop :=
  ∃ (P : ∀ i, C ⥤ D.obj i)
    (e : ∀ {i j : J} (f : i ⟶ j), P i ⋙ (D.map f).toFunctor ≅ P j),
    (∀ i, (P i).IsLeftAdjoint) ∧
    (∀ X : C, Coherent D (fun i => (P i).obj X) (fun f => (e f).app X)) ∧
    (∀ (X Y : C) (u : ∀ i, (P i).obj X ⟶ (P i).obj Y),
      (∀ ⦃i j : J⦄ (f : i ⟶ j),
        (D.map f).toFunctor.map (u i) ≫ (e f).hom.app Y = (e f).hom.app X ≫ u j) →
      ∃! a : X ⟶ Y, ∀ i, (P i).map a = u i) ∧
    (∀ (Z : ∀ i, D.obj i)
      (s : ∀ {i j : J} (f : i ⟶ j), (D.map f).toFunctor.obj (Z i) ≅ Z j),
      Coherent D Z s →
      ∃ (X : C) (t : ∀ i, (P i).obj X ≅ Z i),
        ∀ ⦃i j : J⦄ (f : i ⟶ j), (D.map f).toFunctor.map (t i).hom ≫ (s f).hom =
          (e f).hom.app X ≫ (t j).hom)

/-- Is every locally presentable category a small limit in Pr^L
of locally finitely presentable categories and finitary left adjoints? -/
theorem main :
    ∀ (C : Type 1) [Category.{0} C], IsLocallyPresentable.{0} C →
      ∃ (I : Type) (_ : SmallCategory I) (A : I ⥤ Cat.{0, 1}),
        IsDiagramInPrLOmega A ∧ PresentsLimit A C := by
  sorry

end OMA.S_mo_307561_c2
