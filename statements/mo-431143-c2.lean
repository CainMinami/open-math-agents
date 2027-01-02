-- corrects: mo-431143
import Mathlib

/-!
Does there exist an explicit formula for the underlying object of a coproduct of coherently
associative algebras?, https://mathoverflow.net/questions/431143
Credit: @pankajarm
Background result: the classical 1-categorical case in sets; the ∞-categorical question in a general monoidal
∞-category is not covered.
`main` proves, for two monoids `M false`, `M true` (associative algebras in `(Set, ×)`), that the
underlying set of their coproduct `Monoid.CoprodI M` is the set of alternating reduced words: the map
`Word.prod` from reduced words (letters `≠ 1`, adjacent letters from different factors) is a bijection;
and that this set is infinite as soon as both monoids are nontrivial. So for finite nontrivial monoids it is not
in bijection with the product `M false × M true`, which the commutative case would give.
The first part is the standard normal form theorem for free products, which Mathlib already contains. The earlier
edition of this problem treats augmented algebras `1 ⊕ Ā`; here the monoids are arbitrary, for example groups.
-/

namespace OMA.S_mo_431143_c2

theorem main :
    ∀ (M : Bool → Type) [∀ i, Monoid (M i)],
      Function.Bijective (fun w : Monoid.CoprodI.Word M => w.prod) ∧
      ((∀ i, Nontrivial (M i)) → Infinite (Monoid.CoprodI M)) := by sorry

end OMA.S_mo_431143_c2
