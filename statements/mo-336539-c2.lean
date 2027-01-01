-- corrects: mo-336539
import Mathlib

/-!
MathOverflow 336539. Take any functor from spaces to graded abelian groups,
in particular integral homology with its degreewise action on maps.
Push forward the objects, arrows and reflexive graph maps verbatim.
Composition on their new pullback is uniquely determined, even without
a comparison to the image of the old pullback. This concerns internal
categories only, without asserting an enriched homotopy comparison.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_336539_c2

abbrev GradedAb := Discrete ℤ ⥤ AddCommGrpCat.{0}

variable {C : Type 1} [Category.{0} C] [HasPullbacks C] {A X : C}

/-- Internal category laws tested on all generalized elements.
The pullback pairs the target of the first arrow with the source of the next. -/
def Laws (s t : A ⟶ X) (e : X ⟶ A) (m : pullback t s ⟶ A) : Prop :=
  (e ≫ s = 𝟙 X) ∧ (e ≫ t = 𝟙 X) ∧
  (m ≫ s = pullback.fst t s ≫ s) ∧ (m ≫ t = pullback.snd t s ≫ t) ∧
  (∀ (T : C) (a : T ⟶ A) (h : (a ≫ s) ≫ e ≫ t = a ≫ s),
    pullback.lift ((a ≫ s) ≫ e) a (by rw [Category.assoc, h]) ≫ m = a) ∧
  (∀ (T : C) (a : T ⟶ A) (h : a ≫ t = (a ≫ t) ≫ e ≫ s),
    pullback.lift a ((a ≫ t) ≫ e) (by rw [Category.assoc]; exact h) ≫ m = a) ∧
  ∀ (T : C) (a b c : T ⟶ A) (p : a ≫ t = b ≫ s) (q : b ≫ t = c ≫ s)
    (r : (pullback.lift a b p ≫ m) ≫ t = c ≫ s)
    (u : a ≫ t = (pullback.lift b c q ≫ m) ≫ s),
    pullback.lift (pullback.lift a b p ≫ m) c r ≫ m =
      pullback.lift a (pullback.lift b c q ≫ m) u ≫ m

theorem main : ∀ (F : TopCat.{0} ⥤ GradedAb)
    {A X : TopCat.{0}} (s t : A ⟶ X) (e : X ⟶ A) (m : pullback t s ⟶ A),
    Laws s t e m →
    ∃! n : pullback (F.map t) (F.map s) ⟶ F.obj A,
      Laws (F.map s) (F.map t) (F.map e) n := by sorry

end OMA.S_mo_336539_c2
