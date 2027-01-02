-- corrects: mo-402371
import Mathlib

/-!
Quadratic L-theory in the Witt presentation of A. Ranicki, Additive L-Theory
(1989), §2, Definitions 2.1–2.11. The middle degree i contributes the
Koszul sign of interchanging two degree-i factors. Even dimensions use
forms, odd dimensions use formations. No comparison with a chain complex
model is assumed or claimed.
-/

open CategoryTheory CategoryTheory.Limits
namespace OMA.S_mo_402371_c2
noncomputable section

variable (C : Type) [SmallCategory C] [Preadditive C] [HasBinaryBiproducts C]

/-- Additive contravariant duality with coherent bidual identification. -/
structure Duality where
  obj : C → C
  star : ∀ {X Y : C}, (X ⟶ Y) →+ (obj Y ⟶ obj X)
  ident : ∀ X, star (𝟙 X) = 𝟙 (obj X)
  comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), star (f ≫ g) = star g ≫ star f
  bid : ∀ X, X ≅ obj (obj X)
  natural : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (bid Y).hom = (bid X).hom ≫ star (star f)
  coherent : ∀ X, (bid (obj X)).hom ≫ star (bid X).hom = 𝟙 (obj X)

variable {C} (D : Duality C) (ε : ℤ)

def transpose {X : C} (a : X ⟶ D.obj X) := (D.bid X).hom ≫ D.star a

/-- Zero in the coinvariants of signed transposition. -/
def QZero {X : C} (a : X ⟶ D.obj X) : Prop :=
  ∃ b : X ⟶ D.obj X, a = b - ε • transpose D b

def polar {X : C} (a : X ⟶ D.obj X) := a + ε • transpose D a

structure Form where
  X : C
  q : X ⟶ D.obj X
  regular : IsIso (polar D ε q)

variable {D ε}

def preserves (A B : Form D ε) (f : A.X ≅ B.X) : Prop :=
  QZero D ε (A.q - f.hom ≫ B.q ≫ D.star f.hom)

def orthogonal (A B T : Form D ε) (f : (A.X ⊞ B.X) ≅ T.X) : Prop :=
  QZero D ε ((biprod.fst ≫ A.q ≫ D.star biprod.fst) +
    (biprod.snd ≫ B.q ≫ D.star biprod.snd) - f.hom ≫ T.q ≫ D.star f.hom)

structure Lag (A : Form D ε) where
  U : C
  i : U ⟶ A.X
  isotropic : QZero D ε (i ≫ A.q ≫ D.star i)
  split : let p := polar D ε A.q ≫ D.star i
          ∃ (r : A.X ⟶ U) (s : D.obj U ⟶ A.X),
            i ≫ r = 𝟙 U ∧ i ≫ p = 0 ∧ s ≫ p = 𝟙 _ ∧ r ≫ i + p ≫ s = 𝟙 _

structure Formation (D : Duality C) (ε : ℤ) where
  A : Form D ε
  F : Lag A
  G : Lag A

def sends {A B : Form D ε} (f : A.X ≅ B.X) (U : Lag A) (V : Lag B) : Prop :=
  ∃ e : U.U ≅ V.U, U.i ≫ f.hom = e.hom ≫ V.i

def sums {A B T : Form D ε} (f : (A.X ⊞ B.X) ≅ T.X)
    (U : Lag A) (V : Lag B) (W : Lag T) : Prop :=
  ∃ e : (U.U ⊞ V.U) ≅ W.U, biprod.map U.i V.i ≫ f.hom = e.hom ≫ W.i

open FreeAbelianGroup (of)

/-- Metabolic forms are precisely hyperbolic forms here (Proposition 2.6). -/
inductive EvenRel (D : Duality C) (ε : ℤ) : FreeAbelianGroup (Form D ε) → Prop
  | iso (A B : Form D ε) (f : A.X ≅ B.X) (h : preserves (D := D) (ε := ε) A B f) :
      EvenRel D ε (of A - of B)
  | sum (A B T : Form D ε) (f) (h : orthogonal A B T f) :
      EvenRel D ε (of A + of B - of T)
  | metabolic (A : Form D ε) (U : Lag A) : EvenRel D ε (of A)

/-- Killing complementary pairs together with additivity implements
stabilization by the standard hyperbolic formation. -/
inductive OddRel (D : Duality C) (ε : ℤ) : FreeAbelianGroup (Formation D ε) → Prop
  | iso (P Q : Formation D ε) (f) (h : preserves P.A Q.A f)
      (hF : sends f P.F Q.F) (hG : sends f P.G Q.G) : OddRel D ε (of P - of Q)
  | sum (P Q R : Formation D ε) (f) (h : orthogonal P.A Q.A R.A f)
      (hF : sums f P.F Q.F R.F) (hG : sums f P.G Q.G R.G) :
      OddRel D ε (of P + of Q - of R)
  | trivialPair (P : Formation D ε) (h : IsIso (biprod.desc P.F.i P.G.i)) :
      OddRel D ε (of P)
  | triple (A : Form D ε) (F G H : Lag A) :
      OddRel D ε (of ⟨A,F,G⟩ + of ⟨A,G,H⟩ - of ⟨A,F,H⟩)

abbrev Even (D : Duality C) (ε : ℤ) :=
  FreeAbelianGroup (Form D ε) ⧸ AddSubgroup.closure {x | EvenRel D ε x}

abbrev Odd (D : Duality C) (ε : ℤ) :=
  FreeAbelianGroup (Formation D ε) ⧸ AddSubgroup.closure {x | OddRel D ε x}

def witt (D : Duality C) (p ε : ℤ) : AddCommGrpCat.{0} :=
  if p = 0 then AddCommGrpCat.of (Even D ε) else AddCommGrpCat.of (Odd D ε)

def koszul (i : ℤ) : ℤ := if i % 2 = 0 then 1 else -1

abbrev L (D : Duality C) (n : ℤ) := witt D (n % 2) (koszul (n / 2))

def classOf (A : Form D 1) : L D 0 :=
  QuotientAddGroup.mk' (AddSubgroup.closure {x | EvenRel D 1 x}) (of A)

/-- Raising dimension by two reverses the sign. Iterating gives an
additive isomorphism in every integer degree. In degree zero the map
from nonsingular quadratic structures is onto, isometry invariant,
additive under orthogonal sum, and kills every form with a Lagrangian. -/
theorem main :
    ∀ (A : Type) [SmallCategory A] [Preadditive A] [HasBinaryBiproducts A]
      [HasZeroObject A] (d : Duality A),
    (∀ n : ℤ, koszul ((n + 2) / 2) = -koszul (n / 2) ∧
      Nonempty (L d n ≃+ L d (n + 4))) ∧
    Function.Surjective (classOf (D := d)) ∧
    (∀ (P Q : Form d 1) (f : P.X ≅ Q.X), preserves P Q f → classOf P = classOf Q) ∧
    (∀ (P Q R : Form d 1) (f : (P.X ⊞ Q.X) ≅ R.X),
      orthogonal P Q R f → classOf P + classOf Q = classOf R) ∧
    (∀ (P : Form d 1), Lag P → classOf P = 0) := by sorry
end
end OMA.S_mo_402371_c2
