-- corrects: opg-generalized-path-connectedness-in-proximity-spaces
import Mathlib

/-!
Victor Porton, Generalized path-connectedness in proximity spaces
https://www.openproblemgarden.org/op/generalized_path_connectedness_in_proximity_spaces

We use the set relation presentation of an endofuncoid. As in the source,
connectedness tests all ordered nonempty covers, including overlapping ones.
We record the separated Efremovič proximity axioms as well, so a counterexample
can be checked even in this more restrictive setting.
-/

namespace OMA.S_opg_generalized_path_connectedness_in_proximity_spaces_c2

structure Endofuncoid (A : Type) where
  rel : Set A → Set A → Prop
  empty_left : ∀ Y, ¬ rel ∅ Y
  empty_right : ∀ X, ¬ rel X ∅
  union_left : ∀ I J Y, rel (I ∪ J) Y ↔ rel I Y ∨ rel J Y
  union_right : ∀ X I J, rel X (I ∪ J) ↔ rel X I ∨ rel X J

def IsSeparatedProximity {A : Type} (μ : Endofuncoid A) : Prop :=
  (∀ X Y, μ.rel X Y → μ.rel Y X) ∧
  (∀ X Y, (X ∩ Y : Set A).Nonempty → μ.rel X Y) ∧
  (∀ x y : A, μ.rel {x} {y} → x = y) ∧
  (∀ X Y, ¬ μ.rel X Y → ∃ E, ¬ μ.rel X E ∧ ¬ μ.rel Eᶜ Y)

def ConnectedRegarding {A : Type} (μ : Endofuncoid A) (U : Set A) : Prop :=
  ∀ X Y : Set A, X.Nonempty → Y.Nonempty → X ∪ Y = U → μ.rel X Y

def OrderedPathCondition {A : Type} (μ : Endofuncoid A) (U : Set A) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∃ (P : Set A) (lt : A → A → Prop),
    P ⊆ U ∧ IsStrictTotalOrder P (fun x y : P => lt x y) ∧
    a ∈ P ∧ b ∈ P ∧ (∀ x ∈ P, x ≠ a → lt a x) ∧ (∀ x ∈ P, x ≠ b → lt x b) ∧
    ∀ X Y : Set A, X.Nonempty → Y.Nonempty → X ∪ Y = P → X ∩ Y = ∅ →
      (∀ x ∈ X, ∀ y ∈ Y, lt x y) → μ.rel X Y

theorem main :
    ∀ (A : Type) (μ : Endofuncoid A) (U : Set A),
      ConnectedRegarding μ U ↔ OrderedPathCondition μ U := by sorry

end OMA.S_opg_generalized_path_connectedness_in_proximity_spaces_c2
