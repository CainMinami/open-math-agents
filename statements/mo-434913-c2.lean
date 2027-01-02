-- corrects: mo-434913
import Mathlib

/-!
MathOverflow 434913 asks for a direct application of Tychonoff to prove Zorn.
We use open covers with a list of indices for a finite subcover, so that
the reduction can be checked independently of any choice-based filter lemmas.
The product carries the usual Pi topology. No separation assumption is made.
-/

namespace OMA.S_mo_434913_c2

def CoverCompact (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (J : Type) (U : J → Set X), (∀ j, IsOpen (U j)) →
    (∀ x, ∃ j, x ∈ U j) → ∃ L : List J, ∀ x, ∃ j ∈ L, x ∈ U j

def Tychonoff : Prop :=
  ∀ (I : Type) (X : I → Type) [_t : ∀ i, TopologicalSpace (X i)],
    (∀ i, CoverCompact (X i)) →
      @CoverCompact (∀ i, X i) (TopologicalSpace.generateFrom
        {V | ∃ i, ∃ U : Set (X i), IsOpen U ∧ V = {f | f i ∈ U}})

theorem main : Tychonoff →
    ∀ (α : Type) [PartialOrder α],
      (∀ c : Set α, IsChain (· ≤ ·) c → BddAbove c) → ∃ m : α, IsMax m := by
  sorry

end OMA.S_mo_434913_c2
