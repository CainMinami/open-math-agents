-- corrects: mo-270904
import Mathlib

/-!
Faithful earths of categories, https://mathoverflow.net/questions/270904
Credit: @pankajarm
Small sets are those of `Type`; categories have morphism types in `Type 1` (objects in `Type` for the example of (1),
in `Type 1` in (2)). Proved: (1) there is a
category that is not locally small but admits a conservative functor to `Type` (it answers Q1, the existence of a good
non-locally-small category); (2) a category with a faithful conservative functor to `Type` is locally small, so good and
concrete forces local smallness. Both are Noah Schweber's remarks in a comment; the example built in the proof is a
one-object variant of his (a free monoid on a proper class of generators). This is a partial answer: Q2
(characterising good categories) and Q3 (faithful earths, the place of `HTop`) are not covered.
-/

namespace OMA.S_mo_270904_c2

open CategoryTheory

theorem main :
    (∃ (C : Type) (_ : Category.{1} C),
      ¬ LocallySmall.{0} C ∧ ∃ F : C ⥤ Type, F.ReflectsIsomorphisms) ∧
    (∀ (C : Type 1) [Category.{1} C] (F : C ⥤ Type), F.Faithful → F.ReflectsIsomorphisms →
      LocallySmall.{0} C) := by sorry

end OMA.S_mo_270904_c2
