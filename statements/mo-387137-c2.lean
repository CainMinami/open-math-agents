-- corrects: mo-387137
import Mathlib

/-!
# Discretization of objects of a monoidal category (MO 387137)

We formalize the author's global-point proposal and its precise universal
property. The free enriched category on the points of X represents maps
from those points to object sets. This is natural by precomposition with
the displayed action on arrows and postcomposition with enriched functors.
Only preservation of the initial object by (-) ⊗ B is needed.

This construction sees only points. The stronger analogy with the string
of adjunctions has a general obstruction. Over a base with a zero object,
even the two hom-set equivalences for π₀ ⊣ disc ⊣ Obj are impossible for
ANY assignment of enriched categories to base objects. We need not assume
naturality to rule them out.
-/

namespace OMA.S_mo_387137_c2

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem main :
    ∀ (V : Type 1) [Category.{0} V] [MonoidalCategory V] [HasInitial V],
      (∀ B : V, IsInitial ((⊥_ V) ⊗ B)) →
      (∃ (D : V → EnrichedCat.{0,1,0} V) (p : ∀ X : V, (𝟙_ V ⟶ X) ≃ D X)
          (act : ∀ {X Y : V}, (X ⟶ Y) → EnrichedFunctor V (D X) (D Y)),
        (∀ X (x : D X), (x ⟶[V] x) = 𝟙_ V) ∧
        (∀ X (x y : D X), x ≠ y → (x ⟶[V] y) = ⊥_ V) ∧
        (∀ {X Y : V} (f : X ⟶ Y) (x : 𝟙_ V ⟶ X),
          (act f).obj (p X x) = p Y (x ≫ f)) ∧
        (∀ X : V, act (𝟙 X) = EnrichedFunctor.id V (D X)) ∧
        (∀ {X Y Z : V} (f : X ⟶ Y) (g : Y ⟶ Z),
          act (f ≫ g) = EnrichedFunctor.comp V (act f) (act g)) ∧
        (∀ (X : V) (C : EnrichedCat.{0,1,0} V),
          Function.Bijective (fun F : EnrichedFunctor V (D X) C =>
            fun x : 𝟙_ V ⟶ X => F.obj (p X x)))) ∧
      (∀ Z : V, IsZero Z →
        ¬ ∃ (L : EnrichedCat.{0,1,0} V → V) (D : V → EnrichedCat.{0,1,0} V)
            (R : EnrichedCat.{0,1,0} V → V),
          ∀ (C : EnrichedCat.{0,1,0} V) (X : V),
            Nonempty ((L C ⟶ X) ≃ EnrichedFunctor V C (D X)) ∧
            Nonempty (EnrichedFunctor V (D X) C ≃ (X ⟶ R C))) := by
  sorry

end OMA.S_mo_387137_c2
