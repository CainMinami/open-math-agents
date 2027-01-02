-- corrects: mo-492915
import Mathlib

/-!
Is D_fd(A) a Krull–Schmidt category?, https://mathoverflow.net/questions/492915
Credit: @pankajarm
Background result: the criterion suggested in Chris H's comment, with proof, for a general category. `C` is a `k`-linear
category with finite direct sums in which idempotents split and every endomorphism algebra is finite dimensional over the
field `k`. `main` proves: (1) every object of `C` is a finite direct sum of objects with local endomorphism ring, which is
the usual definition of a Krull–Schmidt category; (2) an object has local endomorphism ring exactly when it is nonzero and
its only idempotent endomorphisms are `0` and `1`, that is, when it is indecomposable.
For the question one takes `C = D_fd(A)`; this answers it positively for those `A` for which endomorphism algebras in
`D_fd(A)` are finite dimensional. That `D_fd(A)` satisfies the hypotheses on `C` is not proved here, and algebras `A`
without this finiteness are not treated. The uniqueness of the decomposition is not part of the statement.
-/

namespace OMA.S_mo_492915_c2

open CategoryTheory CategoryTheory.Limits

/-- Every object is a finite direct sum of objects with local endomorphism ring. -/
def IsKrullSchmidt (C : Type 1) [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C] : Prop :=
  ∀ X : C, ∃ (n : ℕ) (Y : Fin n → C), (∀ i, IsLocalRing (End (Y i))) ∧ Nonempty (X ≅ ⨁ Y)

theorem main : ∀ (k : Type) [Field k] (C : Type 1) [Category.{0} C] [Preadditive C] [Linear k C]
    [HasFiniteBiproducts C] [IsIdempotentComplete C],
    (∀ X : C, Module.Finite k (X ⟶ X)) →
    IsKrullSchmidt C ∧
    ∀ X : C, IsLocalRing (End X) ↔ ¬ IsZero X ∧ ∀ p : X ⟶ X, p ≫ p = p → p = 0 ∨ p = 𝟙 X := by sorry

end OMA.S_mo_492915_c2
