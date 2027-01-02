-- corrects: mo-458416
import Mathlib

/-!
Rings where all indecomposable modules are projective or injective, https://mathoverflow.net/questions/458416
Credit: @pankajarm

The local case of the question, with no noetherian hypothesis: for a commutative local ring `A` the residue module
`A / m` is indecomposable (it is simple and nonzero), and if it is projective or injective then `A` is a field. So a
commutative local ring all of whose indecomposable modules are projective or injective is a field, which is the `K`
entry of the asker's list. The parent statement is an equivalence with semisimplicity for commutative
noetherian rings; new here is that in the local case the noetherian hypothesis is not needed and that only the residue
module is used. Rings whose simple modules are all projective or injective are the generalized V-rings that rschwieb
mentions in a comment.
This is a partial answer: nothing is claimed for non-local or noncommutative rings, and the classification of
semiperfect noetherian rings asked for is not covered.
-/

namespace OMA.S_mo_458416_c2

open IsLocalRing

theorem main : ∀ (A : Type) [CommRing A] [IsLocalRing A],
    (Nontrivial (A ⧸ maximalIdeal A) ∧
      ∀ p q : Submodule A (A ⧸ maximalIdeal A), IsCompl p q → p = ⊥ ∨ q = ⊥) ∧
    ((Module.Projective A (A ⧸ maximalIdeal A) ∨ Module.Injective A (A ⧸ maximalIdeal A)) →
      IsField A) := by sorry

end OMA.S_mo_458416_c2
