-- corrects: mo-251914
import Mathlib

/-!
Brendan Fong, https://mathoverflow.net/questions/251914

In an abelian category it suffices that E contain the epimorphisms.
This covers the epi-mono system, for example on modules over any ring.
In Set with its surjection-injection system the precise condition is
difunctionality of the image relation. Even restricting both legs to
surjections (A = E) does not suffice, hence neither does E ≤ A.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_251914_c2

def UniqueFillers {C : Type 1} [Category.{0} C] (E M : MorphismProperty C) : Prop :=
  ∀ {U V S T : C} (e : U ⟶ V) (m : S ⟶ T), E e → M m →
    ∀ (a : U ⟶ S) (b : V ⟶ T), a ≫ m = e ≫ b →
      ∃! d : V ⟶ S, e ≫ d = a ∧ d ≫ m = b

noncomputable def comparison {C : Type 1} [Category.{0} C] [HasPullbacks C]
    [HasPushouts C] {N X Y : C} (f : N ⟶ X) (g : N ⟶ Y) :=
  pullback.lift f g (pushout.condition (f := f) (g := g))

def Rectangular {N X Y : Type} (f : N ⟶ X) (g : N ⟶ Y) : Prop :=
  ∀ a b c : N, g a = g b → f b = f c → ∃ d, f d = f a ∧ g d = g c

theorem main :
    (∀ {C : Type 1} [Category.{0} C] [Abelian C] [HasPullbacks C] [HasPushouts C]
      (E M A : MorphismProperty C) [E.IsWeakFactorizationSystem M]
      [E.IsStableUnderBaseChange], UniqueFillers E M →
      MorphismProperty.isomorphisms C ≤ A →
      ∀ [A.IsStableUnderComposition] [A.IsStableUnderCobaseChange],
      MorphismProperty.epimorphisms C ≤ E →
      ∀ {N X Y : C} (f : N ⟶ X) (g : N ⟶ Y), A f → A g → E (comparison f g)) ∧
    (∀ {N X Y : Type} (f : N ⟶ X) (g : N ⟶ Y),
      Epi (comparison f g) ↔ Rectangular f g) ∧
    (∃ f g : Fin 3 ⟶ Bool, Epi f ∧ Epi g ∧ ¬ Epi (comparison f g)) := by sorry

end OMA.S_mo_251914_c2
