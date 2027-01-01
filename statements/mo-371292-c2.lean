-- corrects: mo-371292
import Mathlib

/-!
MathOverflow 371292. We use ordinary categorical subobjects with their factorization
order. Inverse image is specified by the universal property on all test arrows,
so pullbacks of monomorphisms suffice. Quantale morphisms preserve all joins and
multiplication. No unit or commutativity is assumed.

The review's non-Heyting requirement is witnessed by a missing relative
pseudocomplement in some fibre. In a complete lattice the condition on all
common lower bounds of a and x says precisely that their meet lies below b.
-/

namespace OMA.S_mo_371292_c2

open CategoryTheory

def HasImplication {P : Type*} [PartialOrder P] (a b : P) : Prop :=
  ∃ r : P, ∀ x : P, x ≤ r ↔ ∀ z : P, z ≤ a → z ≤ x → z ≤ b

def QuantaleOn {P : Type*} [PartialOrder P] (mul : P → P → P) : Prop :=
  (∀ S : Set P, ∃ u, IsLUB S u) ∧
  (∀ a b c, mul (mul a b) c = mul a (mul b c)) ∧
  ∀ (a : P) (S : Set P) (u : P), IsLUB S u →
    IsLUB (mul a '' S) (mul a u) ∧
    IsLUB ((fun x => mul x a) '' S) (mul u a)

theorem main :
    ∃ (C : Type 1) (_cat : Category.{1} C) (Ω : C)
      (χ : ∀ X : C, Subobject X ≃ (X ⟶ Ω))
      (pull : ∀ {X Y : C}, (X ⟶ Y) → Subobject Y → Subobject X)
      (mul : ∀ X : C, Subobject X → Subobject X → Subobject X),
      (∀ X, QuantaleOn (mul X)) ∧
      (∀ {X Y : C} (f : X ⟶ Y) (s : Subobject Y) {T : C} (g : T ⟶ X),
        (pull f s).Factors g ↔ s.Factors (g ≫ f)) ∧
      (∀ {X Y : C} (f : X ⟶ Y) (s : Subobject Y), χ X (pull f s) = f ≫ χ Y s) ∧
      (∀ {X Y : C} (f : X ⟶ Y) (s t : Subobject Y),
        pull f (mul Y s t) = mul X (pull f s) (pull f t)) ∧
      (∀ {X Y : C} (f : X ⟶ Y) (S : Set (Subobject Y)) (u : Subobject Y),
        IsLUB S u → IsLUB (pull f '' S) (pull f u)) ∧
      (∃ (X : C) (a b : Subobject X), ¬ HasImplication a b) := by sorry

end OMA.S_mo_371292_c2
