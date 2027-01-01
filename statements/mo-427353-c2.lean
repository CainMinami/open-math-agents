-- corrects: mo-427353
import Mathlib

/-!
Do you know any deep paradoxes or controversial hypothesis in category theory similar to those we
have in set theory?, https://mathoverflow.net/questions/427353
Credit: @pankajarm

Background result: the question is open-ended; `main` proves a precise paradox named in its
comments, Freyd's theorem that completeness and smallness collapse a category to an order
(comment by მამუკა ჯიბლაძე), in the sharper form pointed out by Alec Rhea. It says:
(1) in any category `C` with small hom-sets, if the single power of `Y` indexed by the collection of all arrows of `C`
exists, then there is at most one arrow `X ⟶ Y` for every `X`; (2) a small category has all small
limits if and only if it is thin and every small family of objects has a greatest lower bound;
(3) the size hypotheses matter: the category of types has all small products and is not thin, and
there is a small category with all finite products which is not thin.
Other candidate paradoxes of category theory are not covered.
-/

namespace OMA.S_mo_427353_c2

open CategoryTheory CategoryTheory.Limits

/-- At most one arrow between any two objects. -/
def Thin (C : Type*) [Category C] : Prop := ∀ X Y : C, Subsingleton (X ⟶ Y)

/-- `m` is a greatest lower bound of the family `F`, for the relation "there is an arrow". -/
def IsMeet {C J : Type*} [Category C] (F : J → C) (m : C) : Prop :=
  (∀ j, Nonempty (m ⟶ F j)) ∧ ∀ x : C, (∀ j, Nonempty (x ⟶ F j)) → Nonempty (x ⟶ m)

theorem main :
    (∀ (C : Type 1) [Category.{0} C] (Y : C), HasProduct (fun _ : Arrow C => Y) →
      ∀ X : C, Subsingleton (X ⟶ Y)) ∧
    (∀ (C : Type) [SmallCategory C],
      HasLimits C ↔ (Thin C ∧ ∀ (J : Type) (F : J → C), ∃ m : C, IsMeet F m)) ∧
    (HasProducts.{0} (Type) ∧ ¬ Thin (Type)) ∧
    (∃ (C : Type) (_ : SmallCategory C), HasFiniteProducts C ∧ ¬ Thin C) := by sorry

end OMA.S_mo_427353_c2
