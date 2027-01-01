-- corrects: mo-408947
import Mathlib

/-!
Functorial factorisation in a double category
https://mathoverflow.net/questions/408947

We give a nontrivial example in Cat/Prof itself. For boff we state factorisation,
orthogonality and functoriality (the unique comparison between any two chosen
factorisations necessarily respects identities and composition). Both classes
contain all isomorphisms and are closed under composition by their definitions.
A functor outside both classes rules out both trivial systems.

In fact there can be no proposed counterexample, even for the folk WFS.
We quantify over arbitrary pairs of vertical decompositions, so this covers
comprehensive, folk and boff without needing their individual constructions.
Profunctors are uncurried, with the first variable contravariant. A cell is a
natural transformation to the restriction of the lower profunctor. We write
the vertical sides as composites directly, and require equality of pasted cells.
-/
namespace OMA.S_mo_408947_c2
open CategoryTheory

def BoffFactorization : Prop :=
  ∀ (A C : Cat.{0,0}) (f : A ⥤ C),
    ∃ (X : Cat.{0,0}) (e : A ⥤ X) (m : X ⥤ C),
      Function.Bijective e.obj ∧ m.Full ∧ m.Faithful ∧ e ⋙ m = f

def BoffOrthogonal : Prop :=
  ∀ (A X Y D : Cat.{0,0}) (e : A ⥤ X) (n : Y ⥤ D),
    Function.Bijective e.obj → n.Full → n.Faithful →
    ∀ (u : A ⥤ Y) (v : X ⥤ D), u ⋙ n = e ⋙ v →
      ∃! h : X ⥤ Y, e ⋙ h = u ∧ h ⋙ n = v

def BoffFunctorial : Prop :=
  ∀ (A B X Y C D : Cat.{0,0}) (e : A ⥤ X) (m : X ⥤ C)
    (i : B ⥤ Y) (n : Y ⥤ D),
    Function.Bijective e.obj → m.Full → m.Faithful →
    Function.Bijective i.obj → n.Full → n.Faithful →
    ∀ (u : A ⥤ B) (v : C ⥤ D), u ⋙ (i ⋙ n) = (e ⋙ m) ⋙ v →
      ∃! h : X ⥤ Y, e ⋙ h = u ⋙ i ∧ h ⋙ n = m ⋙ v

def BoffNontrivial : Prop :=
  ∃ (A B : Cat.{0,0}) (f : A ⥤ B),
    ¬ Function.Bijective f.obj ∧ ¬ (f.Full ∧ f.Faithful)

def AllProfCellsFactor : Prop :=
  ∀ (A B X Y C D : Cat.{0,0}) (e : A ⥤ X) (m : X ⥤ C)
    (i : B ⥤ Y) (n : Y ⥤ D)
    (P : Aᵒᵖ × B ⥤ Type) (Q : Cᵒᵖ × D ⥤ Type)
    (α : P ⟶ ((e ⋙ m).op.prod (i ⋙ n) ⋙ Q)),
    ∃ (H : Xᵒᵖ × Y ⥤ Type) (β : P ⟶ (e.op.prod i ⋙ H))
      (γ : H ⟶ (m.op.prod n ⋙ Q)),
      β ≫ Functor.whiskerLeft (e.op.prod i) γ = α

theorem main : BoffFactorization ∧ BoffOrthogonal ∧ BoffFunctorial ∧
    BoffNontrivial ∧ AllProfCellsFactor := by sorry

end OMA.S_mo_408947_c2
