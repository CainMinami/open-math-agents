-- corrects: mo-34949
import Mathlib

namespace OMA.S_mo_34949_c2

open CategoryTheory CategoryTheory.Limits

/-!
MathOverflow 34949. We use the repeated-object interpretation in the author's
parallel-arrow and commuting-triangle examples. The index category records
paths modulo the stipulated relations. A cube is a commutative diagram on
the subsets of a finite coordinate set, ordered by inclusion.

Inclusion is on the labels, allowing different occurrences of the same
object. Every string of nonidentity arrows must occur together along one
edge path, with the entire restricted functor equal to the given string.
This includes isolated objects and all composites, also when two different
paths give the same morphism. No choice of a unique position for each object
is required, which would preclude the parallel-arrow example.
-/

def Acyclic (I : Type) [SmallCategory I] : Prop :=
  (∀ (X Y : I), (X ⟶ Y) → (Y ⟶ X) → X = Y) ∧
  (∀ (X : I) (f : X ⟶ X), f = 𝟙 X)

def IsString {I : Type} [SmallCategory I] {k : ℕ} (P : Fin (k + 1) ⥤ I) : Prop :=
  ∀ (i j : Fin (k + 1)) (h : i.val + 1 = j.val),
    ¬ IsIso (P.map (homOfLE (show i ≤ j from by omega)))

def Includes {I : Type} [SmallCategory I] {C : Type 1} [Category.{0} C]
    {A : Type} (D : I ⥤ C) (Q : Finset A ⥤ C) : Prop :=
  ∀ (k : ℕ) (P : Fin (k + 1) ⥤ I), IsString P →
    ∃ L : Fin (k + 1) ⥤ Finset A,
      (∀ i, (L.obj i).card = (L.obj 0).card + i.val) ∧ L ⋙ Q = P ⋙ D

theorem main :
    ∀ (I : Type) [SmallCategory I] [FinCategory I], Acyclic I →
    ∀ (C : Type 1) [Category.{0} C] [Preadditive C] [HasZeroObject C]
      (D : I ⥤ C), ∃ (A : Type) (_ : Finite A) (Q : Finset A ⥤ C), Includes D Q := by
  sorry

end OMA.S_mo_34949_c2
