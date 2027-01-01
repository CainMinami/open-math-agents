-- corrects: mo-90421
import Mathlib

/-!
https://mathoverflow.net/questions/90421

We classify pointwise inference for arbitrary truth functions of diagram
properties. C denotes the opposite of the indexing category, so C ⥤ Type
is a presheaf category. A diagram is curried in the order C then J.
Atoms may be any jointly detected and preserved tests (e.g. monicity
of specified arrows, or specified cones being limiting). No pointwise
assumption is made on their logical combination F.
-/
namespace OMA.S_mo_90421_c2

open CategoryTheory

structure Tests (J : Type) [SmallCategory J] (A : Type) where
  sets : (J ⥤ Type) → Set A
  global : ∀ {C : Type} [SmallCategory C], (J ⥤ (C ⥤ Type)) → Set A
  detects : ∀ {C : Type} [SmallCategory C] (D : C ⥤ (J ⥤ Type)) (a : A),
    a ∈ global D.flip ↔ ∀ c, a ∈ sets (D.obj c)

/-- A possibly infinitary definite Horn theory on the original atoms. -/
def Models {A : Type} (H : Set (Set A × A)) (s : Set A) : Prop :=
  ∀ p a, (p, a) ∈ H → p ⊆ s → a ∈ s

/-- Exact criterion for applying a Set result object by object, including
when it holds only on the particular fibres under consideration. -/
theorem main : ∀ (J : Type) [SmallCategory J] (A : Type) (T : Tests J A)
    (F : Set A → Prop),
    (∀ (C : Type) [SmallCategory C] (D : C ⥤ (J ⥤ Type)),
      (∀ c, F (T.sets (D.obj c))) → F (T.global D.flip)) ↔
    ∃ H : Set (Set A × A),
      (∀ X : J ⥤ Type, F (T.sets X) → Models H (T.sets X)) ∧
      (∀ (C : Type) [SmallCategory C] (D : C ⥤ (J ⥤ Type)),
        Models H (T.global D.flip) → F (T.global D.flip)) := by sorry

end OMA.S_mo_90421_c2
