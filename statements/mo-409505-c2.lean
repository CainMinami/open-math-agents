-- corrects: mo-409505
import Mathlib

/-!
# Irreducibility in a category
https://mathoverflow.net/questions/409505

We compare data by what they determine on a fixed category. For the whole
factorization problem (which finite multisets factor which objects, modulo
units), the ternary splitting relation is a least sufficient invariant.
This invariant can forget the exact product even up to isomorphism.
For the two predicates alone we give a sharp bound in the hierarchy of
coordinate projections of that relation. Even all binary projections together
fail for each predicate. No absolute minimality among arbitrary encodings of
two yes/no answers is intended.

The relational definitions require no chosen product, coherence or unit.
Presentations serve as reference models for checking agreement with ordinary
factorization, e.g. direct sums, natural number multiplication and ideal
multiplication on isomorphism classes. Prime here means a nonunit satisfying
the divisibility implication, without a separate zero convention.
-/
namespace OMA.S_mo_409505_c2
open CategoryTheory

abbrev Split (C : Type) := C → C → C → Prop

variable {C : Type}

def DividesObj (R : Split C) (x z : C) := ∃ y, R x y z
def UnitObj (R : Split C) (x : C) := ∀ z, DividesObj R x z
def AtomObj (R : Split C) (p : C) :=
  ¬ UnitObj R p ∧ ∀ x y, R x y p → UnitObj R x ∨ UnitObj R y
def PrimeObj (R : Split C) (p : C) :=
  ¬ UnitObj R p ∧ ∀ x y z, R x y z → DividesObj R p z →
    DividesObj R p x ∨ DividesObj R p y

def SamePairs (R S : Split C) :=
  (∀ x y, (∃ z, R x y z) ↔ ∃ z, S x y z) ∧
  (∀ x z, (∃ y, R x y z) ↔ ∃ y, S x y z) ∧
  (∀ y z, (∃ x, R x y z) ↔ ∃ x, S x y z)

variable [Category.{0} C]

structure Presentation (C : Type) [Category.{0} C] where
  M : Type
  [cm : CommMonoid M]
  cls : C → M
  onto : Function.Surjective cls
  iso : ∀ x y, cls x = cls y ↔ Nonempty (x ≅ y)

instance presentationMonoid (P : Presentation C) : CommMonoid P.M := P.cm

def split (P : Presentation C) : Split C :=
  fun x y z => Associated (P.cls x * P.cls y) (P.cls z)

def factors (P : Presentation C) (s : Multiset C) (z : C) :=
  Associated (s.map P.cls).prod (P.cls z)

def Stable (R : Split C) :=
  ∀ x x' y y' z z' : C, (x ≅ x') → (y ≅ y') → (z ≅ z') →
    (R x y z ↔ R x' y' z')

theorem main :
    (∀ (C : Type) [Category.{0} C] (R : Split C), Stable R →
      ∀ p q : C, (p ≅ q) →
        (AtomObj R p ↔ AtomObj R q) ∧ (PrimeObj R p ↔ PrimeObj R q)) ∧
    (∀ (C : Type) [Category.{0} C] (P : Presentation C) (p : C),
      Stable (split P) ∧
      (UnitObj (split P) p ↔ IsUnit (P.cls p)) ∧
      (AtomObj (split P) p ↔ Irreducible (P.cls p)) ∧
      (PrimeObj (split P) p ↔ ¬ IsUnit (P.cls p) ∧
        ∀ a b : P.M, P.cls p ∣ a * b → P.cls p ∣ a ∨ P.cls p ∣ b)) ∧
    (∀ (C : Type) [Category.{0} C] (D : Type) (data : Presentation C → D),
      (∀ P Q, data P = data Q → factors P = factors Q) ↔
      (∀ P Q, data P = data Q → split P = split Q)) ∧
    (∃ (C : Type) (inst : Category.{0} C) (P Q : Presentation C),
      split P = split Q ∧ ∃ x y z, P.cls x * P.cls y = P.cls z ∧
        Q.cls x * Q.cls y ≠ Q.cls z) ∧
    (∃ P Q : Presentation (Discrete (Fin 3)),
      SamePairs (split P) (split Q) ∧
      (∃ p, AtomObj (split P) p ∧ ¬ AtomObj (split Q) p) ∧
      (∃ q, PrimeObj (split Q) q ∧ ¬ PrimeObj (split P) q)) := by sorry

end OMA.S_mo_409505_c2
