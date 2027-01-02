-- corrects: mo-302298
import Mathlib

/-!
Is Feferman's unlimited category theory dead?, https://mathoverflow.net/questions/302298
Credit: @pankajarm

Part 1 is a Cantor theorem for categories that is invariant under equivalence: no category `U` admits a full
functor from the functor category `U ⥤ (0 → 1)` to `U`. Part 2: a collection of categories that contains the
arrow category and is closed under functor categories (Feferman's axiom (b)) has no member into which all
members map by full functors; in particular no member contains every member as a full subcategory up to
equivalence. (Here "universal" is about full subcategories; axiom (a) itself speaks of a category having all
structures of a given type as its objects, which is a different condition and is not formalized.)
Part 3, the repair by size: some category one universe up contains every small category as a full
subcategory, and no category with that property is equivalent to a small one.
This is background for the question: a Cantor obstruction of the kind Ernst used (his argument, named in the
question, concerns reflexive graphs and is not reproduced). Whether the programme can be salvaged, weakenings of
(a)-(c), and other foundations are not covered.
-/

namespace OMA.S_mo_302298_c2

open CategoryTheory

/-- `C` maps to `U` by a full functor (weaker than: `C` is equivalent to a full subcategory of `U`). -/
def FullInto (C U : Cat.{0, 0}) : Prop := ∃ F : C ⥤ U, F.Full

/-- Closure under functor categories, Feferman's axiom (b), for a collection `K` of categories. -/
def ClosedUnderFunctorCategories (K : Cat.{0, 0} → Prop) : Prop :=
  ∀ A B : Cat.{0, 0}, K A → K B → K (Cat.of (A ⥤ B))

theorem main :
    (∀ (U : Type) [Category.{0} U], ¬ ∃ F : (U ⥤ Fin 2) ⥤ U, F.Full) ∧
    (∀ K : Cat.{0, 0} → Prop, K (Cat.of (Fin 2)) → ClosedUnderFunctorCategories K →
      ¬ ∃ U, K U ∧ ∀ C, K C → FullInto C U) ∧
    (∃ (U : Type 1) (_ : Category.{1} U),
      ∀ (C : Type) [Category.{0} C], ∃ F : C ⥤ U, F.Full ∧ F.Faithful ∧ Function.Injective F.obj) ∧
    (∀ (U : Type 1) [Category.{1} U],
      (∀ (C : Type) [Category.{0} C], ∃ F : C ⥤ U, F.Full ∧ F.Faithful) →
      ¬ EssentiallySmall.{0} U) := by sorry

end OMA.S_mo_302298_c2
