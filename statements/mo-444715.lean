import Mathlib

/-!
# A test for lifting fibred adjoints to split adjoints

Source: https://mathoverflow.net/questions/444715
Credit: @czm111111

The question asks for general methods that work for some cases. Here are
two exact criteria, one for an individual map and one uniform in the map.
Use strict indexed categories for split fibrations, with S the opposite
of the base. We give the right adjoint formulation. Left adjoints are
obtained by taking opposite categories in every fibre.

The fibred hypothesis uses the universal arrow description of a fibred
right adjoint. Each object has a terminal arrow from F in its fibre and
that universal property survives every reindexing. This allows coherent
isomorphisms, without specifying any cleavage-preserving right adjoint.
The strict conclusion requires a functor commuting on the nose, with both
unit and counit vertical transformations commuting with reindexing.

The first test only selects objects and arrows in the fibres and checks
equalities. In particular no action of the right adjoint on maps needs to
be supplied. The second test involves only the target, and tests whether
objects can be strictly labelled by formal reindexings of generators,
with compatible isomorphisms to the actual objects.
-/

open CategoryTheory
namespace OMA.S_mo_444715
universe v u

structure Indexed (S : Type u) [Category.{u} S] where
  C : S → Type u
  [cat : ∀ i, Category.{v} (C i)]
  res : ∀ {i j : S}, (i ⟶ j) → (C i ⥤ C j)
  one : ∀ i, res (𝟙 i) = 𝟭 (C i)
  mul : ∀ {i j k : S} (f : i ⟶ j) (g : j ⟶ k), res (f ≫ g) = res f ⋙ res g

variable {S : Type u} [Category.{u} S]

instance fibre (A : Indexed.{v} S) (i : S) : Category.{v} (A.C i) := A.cat i

structure Split (A B : Indexed.{v} S) where
  app : ∀ i, A.C i ⥤ B.C i
  comm : ∀ {i j : S} (f : i ⟶ j), app i ⋙ B.res f = A.res f ⋙ app j

variable {A B : Indexed.{v} S} (F : Split A B)

def Universal {i : S} {x : A.C i} {y : B.C i} (e : (F.app i).obj x ⟶ y) : Prop :=
  ∀ z : A.C i, Function.Bijective (fun k : z ⟶ x => (F.app i).map k ≫ e)

def FibredRight : Prop :=
  ∀ (i : S) (y : B.C i), ∃ (x : A.C i) (e : (F.app i).obj x ⟶ y),
    Universal F e ∧ ∀ {j : S} (f : i ⟶ j),
      Universal F (x := (A.res f).obj x)
        (eqToHom ((Functor.congr_obj (F.comm f) x).symm) ≫ (B.res f).map e)

def ObjectTest : Prop :=
  ∃ (r : ∀ i, B.C i → A.C i) (e : ∀ i y, (F.app i).obj (r i y) ⟶ y)
    (hr : ∀ {i j : S} (f : i ⟶ j) y, (A.res f).obj (r i y) = r j ((B.res f).obj y)),
    (∀ i y, Universal F (e i y)) ∧
    ∀ {i j : S} (f : i ⟶ j) y, (B.res f).map (e i y) =
      eqToHom ((Functor.congr_obj (F.comm f) (r i y)).trans
        (congrArg (F.app j).obj (hr f y))) ≫ e j ((B.res f).obj y)

def SplitRight : Prop :=
  ∃ (G : Split B A) (d : ∀ i, F.app i ⊣ G.app i),
    (∀ {i j : S} (f : i ⟶ j) y, (B.res f).map ((d i).counit.app y) =
      eqToHom ((Functor.congr_obj (F.comm f) ((G.app i).obj y)).trans
        (congrArg (F.app j).obj (Functor.congr_obj (G.comm f) y))) ≫
        (d j).counit.app ((B.res f).obj y)) ∧
    (∀ {i j : S} (f : i ⟶ j) x, (A.res f).map ((d i).unit.app x) =
      (d j).unit.app ((A.res f).obj x) ≫
        eqToHom ((Functor.congr_obj (G.comm f) ((F.app i).obj x)).trans
          (congrArg (G.app j).obj (Functor.congr_obj (F.comm f) x))).symm)

abbrev Label (B : Indexed.{v} S) (i : S) := Σ k : S, (k ⟶ i) × B.C k

abbrev forward {i j : S} (f : i ⟶ j) (a : Label B i) : Label B j :=
  ⟨a.1, a.2.1 ≫ f, a.2.2⟩

abbrev value {i : S} (a : Label B i) : B.C i := (B.res a.2.1).obj a.2.2

def LabelTest (B : Indexed.{v} S) : Prop :=
  ∃ (l : ∀ i, B.C i → Label B i) (e : ∀ i y, value (l i y) ≅ y)
    (hl : ∀ {i j : S} (f : i ⟶ j) y, forward f (l i y) = l j ((B.res f).obj y)),
    ∀ {i j : S} (f : i ⟶ j) y, (B.res f).map (e i y).hom =
      eqToHom ((Functor.congr_obj (B.mul (l i y).2.1 f).symm (l i y).2.2).trans
        (congrArg value (hl f y))) ≫ (e j ((B.res f).obj y)).hom

theorem main : ∀ {S : Type u} [Category.{u} S] (B : Indexed.{v} S),
    (∀ (A : Indexed.{v} S) (F : Split A B), SplitRight F ↔ ObjectTest F) ∧
    ((∀ (A : Indexed.{v} S) (F : Split A B), FibredRight F → SplitRight F) ↔
      LabelTest B) := by
  sorry

end OMA.S_mo_444715
