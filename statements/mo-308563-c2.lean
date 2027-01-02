-- corrects: mo-308563
import Mathlib

/-!
# Internal hom as a right 2-Kan lift
https://mathoverflow.net/questions/308563

We use the variance of the examples. B sends a homomorphism G → H to BG → BH.
Thus P is covariant, F = P* is postcomposition and T(X,Y) = [PX,PY].
The indexing 2-category selecting T is the one-object terminal 2-category.
For pseudofunctors we take the bicategorical universal property (equivalence
of hom categories). We also give the strict computation for groups.
If one keeps pseudonatural comparisons but demands an isomorphism of
hom categories, the last example of distinct isomorphic comparisons
obstructs it, since the source hom category is discrete.

The general criterion works for arbitrary F and T of the indicated types,
including the pair constructed from P. A weak solution need only provide
factorizations up to invertible modification. To obtain a lift we test the
modifications and split off a quotient of the weak solution. To obtain an
internal hom the quotient must carry closed structure, in the sense of
Manzyuk, Closed categories vs. closed multicategories, Definition 2.1.
-/

namespace OMA.S_mo_308563_c2
open CategoryTheory Opposite Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

abbrev Bi (C : Type 1) [Category.{0} C] := Cᵒᵖ × C ⥤ C

section
variable {C : Type 1} [Category.{0} C] (K : Bi C)

abbrev ih (X Y : C) := K.obj (op X, Y)

abbrev act {X X' Y Y' : C} (f : X' ⟶ X) (g : Y ⟶ Y') :
    ih K X Y ⟶ ih K X' Y' := K.map (CategoryTheory.Prod.mkHom f.op g)

structure Closed where
  I : C
  i : ∀ X, X ≅ ih K I X
  iNat : ∀ {X Y} (f : X ⟶ Y), f ≫ (i Y).hom = (i X).hom ≫ act K (𝟙 I) f
  j : ∀ X, I ⟶ ih K X X
  jDin : ∀ {X Y} (f : X ⟶ Y), j X ≫ act K (𝟙 X) f = j Y ≫ act K f (𝟙 Y)
  L : ∀ X Y Z, ih K Y Z ⟶ ih K (ih K X Y) (ih K X Z)
  lNat : ∀ X {Y Y' Z Z'} (f : Y' ⟶ Y) (g : Z ⟶ Z'),
    act K f g ≫ L X Y' Z' = L X Y Z ≫ act K (act K (𝟙 X) f) (act K (𝟙 X) g)
  lDin : ∀ {X X'} (f : X ⟶ X') (Y Z : C),
    L X Y Z ≫ act K (act K f (𝟙 Y)) (𝟙 _) =
    L X' Y Z ≫ act K (𝟙 _) (act K f (𝟙 Z))
  cc1 : ∀ X Y, j Y ≫ L X Y Y = j (ih K X Y)
  cc2 : ∀ X Y, L X X Y ≫ act K (j X) (𝟙 _) = (i (ih K X Y)).hom
  cc3 : ∀ X Y U V,
    L Y U V ≫ act K (𝟙 _) (L X Y V) =
    L X U V ≫ L (ih K X Y) (ih K X U) (ih K X V) ≫ act K (L X Y U) (𝟙 _)
  cc4 : ∀ Y Z, L I Y Z ≫ act K (i Y).hom (𝟙 _) = act K (𝟙 Y) (i Z).hom
  cc5 : ∀ X Y, Function.Bijective (fun f : X ⟶ Y => j X ≫ act K (𝟙 X) f)
end

abbrev Diag (C : Type 1) [Category.{0} C] :=
  LocallyDiscrete (Cᵒᵖ × C) ⥤ᵖ Cat.{0,0}

abbrev Post (C : Type 1) [Category.{0} C] := LocallyDiscrete (Bi C) ⥤ᵖ Diag C

section
variable {C : Type 1} [Category.{0} C] (F : Post C) (T : Diag C)

abbrev Cell (H : Bi C) := F.obj ⟨H⟩ ⟶ T

def pull {H A : Bi C} (f : H ⟶ A) (a : Cell F T A) : Cell F T H :=
  F.map (show LocallyDiscrete.mk H ⟶ LocallyDiscrete.mk A from ⟨f⟩) ≫ a

/-- Every comparison category must be a thin groupoid. -/
def Rigid : Prop := ∀ H (x y : Cell F T H), Subsingleton (x ⟶ y) ∧ ∀ m : x ⟶ y, IsIso m

def Weak (A : Bi C) (a : Cell F T A) : Prop :=
  ∀ H (x : Cell F T H), ∃ f : H ⟶ A, Nonempty (pull F T f a ≅ x)

/-- Equivalence from discrete Nat(H,K) to the category of comparisons,
expressed as essential surjectivity and full faithfulness. -/
def Lift (K : Bi C) : Prop :=
  ∃ e : Cell F T K, Weak F T K e ∧ ∀ H (f g : H ⟶ K),
    Subsingleton (pull F T f e ⟶ pull F T g e) ∧
    ((pull F T f e ⟶ pull F T g e) → f = g)

/-- A split projection identifying parallel arrows indistinguishable by a.
The section followed by a supplies the new comparison. -/
def QuotientOf (A : Bi C) (a : Cell F T A) (K : Bi C) : Prop :=
  ∃ (p : A ⟶ K) (s : K ⟶ A), s ≫ p = 𝟙 K ∧ Nonempty (pull F T (p ≫ s) a ≅ a) ∧
    ∀ H (f g : H ⟶ A), Nonempty (pull F T f a ≅ pull F T g a) → f ≫ p = g ≫ p

def Criterion (R : Bi C → Prop) : Prop :=
  (∃ K, R K ∧ Lift F T K) ↔
  Rigid F T ∧ (∃ A a, Weak F T A a) ∧
    ∀ A a, Weak F T A a → ∃ K, R K ∧ QuotientOf F T A a K
end

/-! In the group case we spell out the entire comparison category in group
coordinates. An object of [BX,BY] is a homomorphism, an arrow is a conjugator.
A functor BH → [BX,BY] picks such an object and an action in its centralizer.
The isomorphisms for changes of both variables are the elements twist.
Multiplication is ordered with the later arrow on the left. -/

abbrev G := GrpCat.{0}
abbrev D := Gᵒᵖ × G
abbrev second : Bi G := CategoryTheory.Prod.snd Gᵒᵖ G

structure Comparison (H : Bi G) where
  base : ∀ X : D, X.1.unop →* X.2
  action : ∀ X : D, H.obj X →* X.2
  central : ∀ X h x, action X h * base X x = base X x * action X h
  twist : ∀ {X Y : D}, (X ⟶ Y) → Y.2
  onBase : ∀ {X Y : D} (f : X ⟶ Y) x,
    twist f * f.2.hom (base X (f.1.unop.hom x)) = base Y x * twist f
  onAction : ∀ {X Y : D} (f : X ⟶ Y) h,
    twist f * f.2.hom (action X h) = action Y ((H.map f).hom h) * twist f
  unit : ∀ X : D, twist (𝟙 X) = 1
  cocycle : ∀ {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z),
    twist (f ≫ g) = twist g * g.2.hom (twist f)

structure Modification {H : Bi G} (a b : Comparison H) where
  val : ∀ X : D, X.2
  onBase : ∀ X x, val X * a.base X x = b.base X x * val X
  onAction : ∀ X h, val X * a.action X h = b.action X h * val X
  square : ∀ {X Y : D} (f : X ⟶ Y), val Y * a.twist f = b.twist f * f.2.hom (val X)

/-- Whiskering the universal comparison (trivial homomorphism, full Y-action)
by B applied to f. -/
def canonical {H : Bi G} (f : H ⟶ second) : Comparison H where
  base _ := 1
  action X := (f.app X).hom
  central := by intros; simp
  twist _ := 1
  onBase := by intros; simp
  onAction := by
    intro X Y u h
    rw [one_mul, mul_one]
    exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom (f.naturality u).symm) h
  unit _ := rfl
  cocycle := by intros; simp

/-- Restriction of any comparison along a natural transformation of bifunctors. -/
def restrict {H K : Bi G} (a : Comparison K) (f : H ⟶ K) : Comparison H where
  base := a.base
  action X := (a.action X).comp (f.app X).hom
  central X h x := a.central X ((f.app X).hom h) x
  twist := a.twist
  onBase := a.onBase
  onAction := by
    intro X Y u h
    have eq : (f.app Y).hom ((H.map u).hom h) = (K.map u).hom ((f.app X).hom h) :=
      DFunLike.congr_fun (congrArg GrpCat.Hom.hom (f.naturality u)) h
    simp only [MonoidHom.comp_apply, eq]
    exact a.onAction u _
  unit := a.unit
  cocycle := a.cocycle

/-- The other conjuncts of main prove thinness and invertibility, so
unique factorization up to modification gives the equivalence on homs. -/
def GroupLift (K : Bi G) (e : Comparison K) : Prop :=
  ∀ H (a : Comparison H), ∃! f : H ⟶ K, Nonempty (Modification (restrict e f) a)

def Strict {H : Bi G} (a : Comparison H) : Prop :=
  ∀ {X Y : D} (u : X ⟶ Y), a.twist u = 1

theorem main :
    (∀ (C : Type 1) [Category.{0} C] (F : Post C) (T : Diag C),
      Criterion F T (fun _ => True) ∧ Criterion F T (fun K => Nonempty (Closed K))) ∧
    (∀ (H : Bi G) (a b : Comparison H), Subsingleton (Modification a b)) ∧
    (∀ (H : Bi G) (a b : Comparison H) (m : Modification a b),
      ∃ n : Modification b a, ∀ X, n.val X * m.val X = 1 ∧ m.val X * n.val X = 1) ∧
    GroupLift second (canonical (𝟙 second)) ∧
    (∀ (K : Bi G) (e : Comparison K), GroupLift K e →
      Nonempty (K ≅ second) ∧ ¬ Nonempty (Closed K)) ∧
    (∀ (H : Bi G) (a : Comparison H), Strict a →
      ∃! f : H ⟶ second, canonical f = a) ∧
    (∃ (H : Bi G) (a b : Comparison H), a ≠ b ∧ Nonempty (Modification a b)) := by sorry

end OMA.S_mo_308563_c2
