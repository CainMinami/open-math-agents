-- corrects: mo-262642
import Mathlib

/-!
MathOverflow 262642. In ordinary two-sorted logic with equality one may
compare objects and arbitrary arrows. Here the total arrow sort is a
dependent sum. Its typing predicate recovers quantification over a hom
type, in particular for the pointwise test with T the terminal object.

For the structural reading we ask for invariance under independent
replacement of the parameters by isomorphic objects. This is a semantic
criterion, not a claim that every formal language has the same syntax.
The results apply to any locally small category of sets, hence require
no extra ETCS axioms. Duplicating representatives preserves the category
up to equivalence but defeats any structural definition of literal equality.
-/
namespace OMA.S_mo_262642_c2
open CategoryTheory

variable {C : Type 1} [Category.{0} C]

abbrev Total (C : Type 1) [Category.{0} C] := Σ A B : C, A ⟶ B

def pack {A B : C} (f : A ⟶ B) : Total C := ⟨A, B, f⟩

def HasType (u : Total C) (A B : C) : Prop := u.1 = A ∧ u.2.1 = B

def Structural (R : C → C → Prop) : Prop :=
  ∀ ⦃A B X Y : C⦄, (A ≅ X) → (B ≅ Y) → (R A B ↔ R X Y)

abbrev Copies (C : Type 1) [Category.{0} C] :=
  InducedCategory C (Prod.fst : C × Bool → C)

theorem main :
    ∀ (C : Type 1) [Category.{0} C],
    (∀ (A B X Y : C) (f : A ⟶ B) (g : X ⟶ Y),
      pack f = pack g ↔ A = X ∧ B = Y ∧ HEq f g) ∧
    (∀ (T A B : C) (f g : A ⟶ B),
      (∀ u : Total C, HasType u T A →
        ∃ x : T ⟶ A, pack x = u ∧ pack (x ≫ f) = pack (x ≫ g)) ↔
      (∀ x : T ⟶ A, x ≫ f = x ≫ g)) ∧
    Structural (fun A B : C => Nonempty (A ≅ B)) ∧
    (Structural (@Eq C) ↔ ∀ A B : C, (A ≅ B) → A = B) ∧
    (inducedFunctor (Prod.fst : C × Bool → C)).IsEquivalence ∧
    (∀ A : C, ∃ X Y : Copies C,
      (inducedFunctor (Prod.fst : C × Bool → C)).obj X = A ∧
      (inducedFunctor (Prod.fst : C × Bool → C)).obj Y = A ∧
      Nonempty (X ≅ Y) ∧ X ≠ Y ∧
      ¬ ∃ R : Copies C → Copies C → Prop, Structural R ∧
        ∀ U V, R U V ↔ U = V) := by sorry

end OMA.S_mo_262642_c2
