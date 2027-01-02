-- corrects: mo-245434
import Mathlib

/-!
MathOverflow 245434, https://mathoverflow.net/questions/245434

For the non-finitely generated ideal in the question, every generating set
survives arbitrary finite deletions, and there is no maximal proper subideal.
The argument uses the relative form of Nakayama's lemma (Stacks, 00DV).
-/

namespace OMA.S_mo_245434_c2

theorem main :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] (I : Ideal R), ¬ I.FG →
      I = IsLocalRing.maximalIdeal R * I →
      ⊥ < I ∧
      (∀ S F : Set R, Ideal.span S = I → F.Finite → Ideal.span (S \ F) = I) ∧
      (∀ J : Ideal R, J < I → ∃ K : Ideal R, J < K ∧ K < I) := by sorry

end OMA.S_mo_245434_c2
