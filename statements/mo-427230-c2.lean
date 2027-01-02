-- corrects: mo-427230
import Mathlib

/-!
# What is the lax colimit of an identity 2-functor?

Tim Campion, https://mathoverflow.net/questions/427230

We give a construction by splitting an endomorphism, with an existence criterion.
We use the strict 2-categorical universal property (isomorphism of hom categories).
The laxity cells point from the leg at x to the composite through y, as in the
question's noncounital comonad. No invertibility of those cells is assumed.
-/

namespace OMA.S_mo_427230_c2

open CategoryTheory Bicategory

variable {C : Type} [Bicategory.{0, 0} C] [Bicategory.Strict C] {A L B : C}

/-- Data for a lax transformation from the identity 2-functor to the constant at A. -/
structure CoconeData (A : C) where
  leg : ∀ x : C, x ⟶ A
  cell : ∀ {x y : C} (f : x ⟶ y), leg x ⟶ f ≫ leg y

/-- Naturality in 2-cells, unit, and composition laws. -/
def Coherent (P : CoconeData A) : Prop :=
  (∀ {x y : C} {f g : x ⟶ y} (η : f ⟶ g), P.cell f ≫ η ▷ P.leg y = P.cell g) ∧
  (∀ x : C, P.cell (𝟙 x) = (λ_ (P.leg x)).inv) ∧
  (∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z),
    P.cell (f ≫ g) = P.cell f ≫ f ◁ P.cell g ≫ (α_ f g (P.leg z)).inv)

/-- Bundle the endpoints so that equality compares the whole arrow. -/
structure Two (A B : C) where
  src : A ⟶ B
  tgt : A ⟶ B
  val : src ⟶ tgt

structure Change (A : C) where
  src : CoconeData A
  tgt : CoconeData A
  app : ∀ x : C, src.leg x ⟶ tgt.leg x

def IsModification (m : Change A) : Prop :=
  Coherent m.src ∧ Coherent m.tgt ∧
  ∀ {x y : C} (f : x ⟶ y), m.app x ≫ m.tgt.cell f = m.src.cell f ≫ f ◁ m.app y

def post (P : CoconeData A) (h : A ⟶ B) : CoconeData B where
  leg x := P.leg x ≫ h
  cell {_ y} f := P.cell f ▷ h ≫ (α_ f (P.leg y) h).hom

def compare₂ (P : CoconeData A) (a : Two A B) : Change B where
  src := post P a.src
  tgt := post P a.tgt
  app x := P.leg x ◁ a.val

def pre (h : L ⟶ A) (a : Two A B) : Two L B :=
  ⟨h ≫ a.src, h ≫ a.tgt, h ◁ a.val⟩

/-- Postcomposition induces a bijection on objects and on all arrows including
their endpoints. These are the object and arrow maps of the comparison functor
C(L,B) → Lax(Id, const B), so this expresses its being an isomorphism. -/
def IsLaxColimit (U : CoconeData L) : Prop :=
  Coherent U ∧ ∀ B : C,
    (∀ h : L ⟶ B, Coherent (post U h)) ∧
    (∀ P : CoconeData B, Coherent P → ∃! h : L ⟶ B, post U h = P) ∧
    (∀ a : Two L B, IsModification (compare₂ U a)) ∧
    (∀ m : Change B, IsModification m → ∃! a : Two L B, compare₂ U a = m)

/-- Only ask for lifts of modifications, without prescribing either lift of
the endpoints and without uniqueness. Identity modifications cover objects. -/
def Covers (W : CoconeData A) : Prop :=
  Coherent W ∧ ∀ (B : C) (m : Change B), IsModification m →
    ∃ a : Two A B, compare₂ W a = m

/-- Each pair of lifts can be equalized separately by some endomorphism fixing W. -/
def Equalizable (W : CoconeData A) : Prop :=
  ∀ (B : C) (a b : Two A B), compare₂ W a = compare₂ W b →
    ∃ d : A ⟶ A, post W d = W ∧ pre d a = pre d b

/-- A left zero in the stabilizer monoid, in diagrammatic order.
In particular, taking d = e gives idempotence. -/
def Absorbs (W : CoconeData A) (e : A ⟶ A) : Prop :=
  post W e = W ∧ ∀ d : A ⟶ A, post W d = W → e ≫ d = e

/-- L is precisely the image of a split absorbing endomorphism of a cover.
The second part computes the universal cocone from any such splitting.
The last two parts describe the coactions and their origin at a universal vertex. -/
theorem main :
    ∀ (C : Type) [Bicategory.{0, 0} C] [Bicategory.Strict C],
    (∀ L : C, (∃ U : CoconeData L, IsLaxColimit U) ↔
      (∃ (A : C) (W : CoconeData A), Covers W) ∧
      ∀ (A : C) (W : CoconeData A), Covers W → Equalizable W ∧
        ∃ (r : A ⟶ L) (i : L ⟶ A), i ≫ r = 𝟙 L ∧ Absorbs W (r ≫ i)) ∧
    (∀ (A L : C) (W : CoconeData A), Covers W → Equalizable W →
      ∀ (r : A ⟶ L) (i : L ⟶ A), i ≫ r = 𝟙 L → Absorbs W (r ≫ i) →
        IsLaxColimit (post W r)) ∧
    (∀ (A : C) (P : CoconeData A), Coherent P →
      (∀ (x y : C) (f : x ⟶ y),
        P.cell (P.leg x) ≫ P.cell f ▷ P.leg A ≫ (α_ f (P.leg y) (P.leg A)).hom =
          P.cell f ≫ f ◁ P.cell (P.leg y)) ∧
      ∀ x : C, P.cell (P.leg x) ≫ P.leg x ◁ P.cell (P.leg A) =
        P.cell (P.leg x) ≫ P.cell (P.leg x) ▷ P.leg A ≫ (α_ _ _ _).hom) ∧
    (∀ (L : C) (U : CoconeData L), IsLaxColimit U →
      ∃! δ : 𝟙 L ⟶ U.leg L, ∀ x : C,
        U.leg x ◁ δ = (ρ_ (U.leg x)).hom ≫ U.cell (U.leg x)) := by
  sorry

end OMA.S_mo_427230_c2
