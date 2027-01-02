-- corrects: mo-380144
import Mathlib

/-!
Can this external injection into a set from its power set, be not isomorphic on membership?,
https://mathoverflow.net/questions/380144
Credit: @pankajarm
A membership structure is a type M with a relation `mem`; `Sub mem Y X` says every member of Y is
a member of X. Part 1 (the diagonal argument in the comment of მამუკა ჯიბლაძე): if F sends the
internal subsets of X injectively into X, then the diagonal collection {F Y : F Y ∉ Y} is not the
set of members of any internal subset of X. Part 2: an extensional membership structure with a
set X with infinitely many members and an external map F that is a bijection from the internal subsets of X onto the members of X
(M = Option (Finset ℕ), finite sets coded by a bijection with ℕ, X = none). The toy is not a model
of Zermelo set theory and the copying axioms are not checked.
Background result: the question whether F can fail to be an ∈-isomorphism, and whether the
question's axioms rule out a bijective F, is not covered.
-/

namespace OMA.S_mo_380144_c2

/-- `Y` is an internal subset of `X`. -/
def Sub {M : Type} (mem : M → M → Prop) (Y X : M) : Prop := ∀ z, mem z Y → mem z X

theorem main :
    (∀ (M : Type) (mem : M → M → Prop) (X : M) (F : M → M),
      (∀ Y, Sub mem Y X → mem (F Y) X) →
      (∀ Y Z, Sub mem Y X → Sub mem Z X → F Y = F Z → Y = Z) →
      ¬ ∃ R, Sub mem R X ∧ ∀ z, mem z R ↔ ∃ Y, Sub mem Y X ∧ z = F Y ∧ ¬ mem (F Y) Y) ∧
    (∃ (M : Type) (mem : M → M → Prop) (X : M) (F : M → M),
      (∀ x y, (∀ z, mem z x ↔ mem z y) → x = y) ∧
      (∀ Y, Sub mem Y X → mem (F Y) X) ∧
      (∀ Y Z, Sub mem Y X → Sub mem Z X → F Y = F Z → Y = Z) ∧
      (∀ z, mem z X → ∃ Y, Sub mem Y X ∧ F Y = z) ∧
      Set.Infinite {z | mem z X}) := by
  sorry

end OMA.S_mo_380144_c2
