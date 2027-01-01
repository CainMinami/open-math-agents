-- corrects: mo-453910
import Mathlib

/-!
MathOverflow 453910, Cisinski–Déglise, Remark 1.1.16.
For a test scheme W take the thin category of subsets of Hom(W,X), with
inclusion as morphisms. This indexed category on schemes restricts to Sch/S.
The two adjunctions below specify the operations by their hom equivalences.
In a thin category the exchange maps are determined by their endpoints.

In the book's diagram take f,g,h to be identities, q = p and q' = p' = id.
Thus both horizontal rows are T --id--> T --p--> S. Delta and Theta
are cartesian. Gamma and Gamma' both have top and left id, bottom and
right p. The required mixed arrow is p# (id)* → p* (id)# (stars here
denote right adjoints). We exhibit an object where no such arrow exists.
-/
namespace OMA.S_mo_453910_c2
open CategoryTheory AlgebraicGeometry

abbrev Fibre (W X : Scheme.{0}) := Set (W ⟶ X)
variable {W X Y : Scheme.{0}}

def pull (f : X ⟶ Y) (B : Fibre W Y) : Fibre W X := {x | x ≫ f ∈ B}
def sharp (f : X ⟶ Y) (A : Fibre W X) : Fibre W Y :=
  {y | ∃ x ∈ A, x ≫ f = y}
def push (f : X ⟶ Y) (A : Fibre W X) : Fibre W Y :=
  {y | ∀ x, x ≫ f = y → x ∈ A}

def ExchangeL {Z T S : Scheme.{0}} (q : Z ⟶ X) (g : Z ⟶ T)
    (f : X ⟶ S) (p : T ⟶ S) (A : Fibre W T) : Prop :=
  sharp q (pull g A) ⊆ pull f (sharp p A)

def ExchangeR {Z T S : Scheme.{0}} (q : Z ⟶ X) (g : Z ⟶ T)
    (f : X ⟶ S) (p : T ⟶ S) (B : Fibre W X) : Prop :=
  pull p (push f B) ⊆ push g (pull q B)

def Mixed {Z T S : Scheme.{0}} (q : Z ⟶ X) (g : Z ⟶ T)
    (f : X ⟶ S) (p : T ⟶ S) (C : Fibre W Z) : Prop :=
  sharp p (push g C) ⊆ push f (sharp q C)

def IndexedLaws (D : Scheme.{0}) : Prop :=
  (∀ (U : Scheme.{0}) (A : Fibre D U), pull (𝟙 U) A = A) ∧
  (∀ {U V R : Scheme.{0}} (a : U ⟶ V) (b : V ⟶ R) (A : Fibre D R),
    pull (a ≫ b) A = pull a (pull b A)) ∧
  (∀ {U V : Scheme.{0}} (a : U ⟶ V) (A : Fibre D U) (B : Fibre D V),
    (sharp a A ⊆ B ↔ A ⊆ pull a B) ∧ (pull a B ⊆ A ↔ B ⊆ push a A)) ∧
  (∀ {Z U T S : Scheme.{0}} (q : Z ⟶ U) (g : Z ⟶ T) (f : U ⟶ S) (p : T ⟶ S),
    (CommSq q g f p → (∀ A : Fibre D T, ExchangeL q g f p A) ∧
      (∀ B : Fibre D U, ExchangeR q g f p B)) ∧
    (IsPullback q g f p → (∀ A : Fibre D T, sharp q (pull g A) = pull f (sharp p A)) ∧
      (∀ C : Fibre D Z, Mixed q g f p C)))

theorem main : ∀ (S : Scheme.{0}), Nonempty S → IndexedLaws S ∧
    ∃ (T : Scheme.{0}) (p : T ⟶ S), Smooth p ∧ Smooth (𝟙 T) ∧
      IsPullback p (𝟙 T) (𝟙 S) p ∧ IsPullback (𝟙 T) (𝟙 T) (𝟙 T) (𝟙 T) ∧
      CommSq (𝟙 T) (𝟙 T) p p ∧ ¬ IsPullback (𝟙 T) (𝟙 T) p p ∧
      ∃ A : Fibre S T, ¬ (pull p (sharp p A) ⊆ sharp (𝟙 T) (pull (𝟙 T) A)) ∧
        ¬ Mixed (𝟙 T) (𝟙 T) p p A := by sorry

end OMA.S_mo_453910_c2
