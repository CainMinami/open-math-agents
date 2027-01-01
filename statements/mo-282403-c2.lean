-- corrects: mo-282403
import Mathlib

open CategoryTheory Opposite
namespace OMA.S_mo_282403_c2

variable {C : Type} [SmallCategory C] (F : Cᵒᵖ ⥤ C ⥤ Type)

abbrev D (X : C) := (F.obj (op X)).obj X

def Match {X Y : C} (f : X ⟶ Y) (x : D F X) (y : D F Y) : Prop :=
  (F.obj (op X)).map f x = (F.map f.op).app Y y

structure El where
  base : C
  val : D F base

instance : SmallCategory (El F) where
  Hom A B := {f : A.base ⟶ B.base // Match F f A.val B.val}
  id A := ⟨𝟙 _, by simp [Match]⟩
  comp {A B E} f g := ⟨f.val ≫ g.val, by
    have h := f.property
    have k := g.property
    unfold Match at *
    rw [Functor.map_comp, types_comp_apply, h, ← NatTrans.naturality_apply, k]
    simp⟩
  id_comp := by intros; apply Subtype.ext; exact Category.id_comp _
  comp_id := by intros; apply Subtype.ext; exact Category.comp_id _
  assoc := by intros; apply Subtype.ext; exact Category.assoc _ _ _

/-!
Adrian Clough, https://mathoverflow.net/questions/282403

The common value a in the question is forced, hence the subtype above.
For each f : X ⟶ Y take the span from D X to D Y with apex
D X ×_{F(X,Y)} D Y. Composable matches map to a match over the composite,
giving the composition comparison of a lax diagram of spans.

An oplax cocone on this diagram assigns a target arrow to each point
of each span, respecting its unit and composition comparisons. When F
ignores the first variable the spans are graphs and this recovers ordinary
oplax cocones on a diagram of discrete categories.
-/

variable (T : Type) [SmallCategory T]

structure SpanCocone where
  leg : ∀ X, D F X → T
  cell : ∀ {X Y} (f : X ⟶ Y) (x : D F X) (y : D F Y),
    Match F f x y → (leg X x ⟶ leg Y y)
  unit : ∀ X x (h : Match F (𝟙 X) x x), cell (𝟙 X) x x h = 𝟙 _
  comp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) x y z
    (h : Match F f x y) (k : Match F g y z) (l : Match F (f ≫ g) x z),
    cell (f ≫ g) x z l = cell f x y h ≫ cell g y z k

def restrict (H : El F ⥤ T) : SpanCocone F T where
  leg X x := H.obj ⟨X, x⟩
  cell {X Y} f x y h := H.map (X := ⟨X,x⟩) (Y := ⟨Y,y⟩) ⟨f,h⟩
  unit X x _ := H.map_id ⟨X,x⟩
  comp {X Y Z} f g x y z h k _ :=
    H.map_comp (X := ⟨X,x⟩) (Y := ⟨Y,y⟩) (Z := ⟨Z,z⟩) ⟨f,h⟩ ⟨g,k⟩

structure Modification (P Q : SpanCocone F T) where
  app : ∀ X x, P.leg X x ⟶ Q.leg X x
  comm : ∀ {X Y} (f : X ⟶ Y) x y (h : Match F f x y),
    P.cell f x y h ≫ app Y y = app X x ≫ Q.cell f x y h

def restrictNat (H K : El F ⥤ T) (α : H ⟶ K) :
    Modification F T (restrict F T H) (restrict F T K) where
  app X x := α.app ⟨X,x⟩
  comm {X Y} f x y h := α.naturality (X := ⟨X,x⟩) (Y := ⟨Y,y⟩) ⟨f,h⟩

/-- A strict cowedge into a discrete set. Its comparison cells are identities,
so it is also an oplax cowedge. Here the parameter lies in F(Y,X). -/
def Cowedge (p : ∀ X, D F X → Bool) : Prop :=
  ∀ {X Y : C} (f : X ⟶ Y) (a : (F.obj (op Y)).obj X),
    p X ((F.map f.op).app X a) = p Y ((F.obj (op Y)).map f a)

/-- The canonical comparison is bijective on objects and on each hom set.
It commutes with postcomposition componentwise. The final clause rules out
the usual oplax coend with the specified diagonal inclusions, even for a
discrete target, by exhibiting a strict cowedge which cannot extend. -/
theorem main :
    (∀ {J : Type} [SmallCategory J] (G : Jᵒᵖ ⥤ J ⥤ Type)
      (A : Type) [SmallCategory A],
      Function.Bijective (restrict G A) ∧
      ∀ H K : El G ⥤ A, Function.Bijective (restrictNat G A H K)) ∧
    (∃ (G : Boolᵒᵖ ⥤ Bool ⥤ Type) (p : ∀ X, D G X → Bool),
      Cowedge G p ∧ ¬ ∃ H : El G ⥤ Discrete Bool,
        ∀ X x, H.obj ⟨X,x⟩ = Discrete.mk (p X x)) := by sorry

end OMA.S_mo_282403_c2
