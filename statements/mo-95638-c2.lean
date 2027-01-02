-- corrects: mo-95638
import Mathlib

/-!
MathOverflow 95638. Work on either standard affine chart of the projective
line, and any integral affine neighbourhood in its inverse image over K = Qbar.
The image of X under K[X] → A is the chart coordinate of the morphism.
The curve condition for a nonconstant map is that its function field
(the local ring at the generic point) is algebraic over the coordinate
ring of the line, equivalently over K(X) for a dominant map. For a constant
map the polynomial kernel already gives an algebraic relation.

A complex point x on the base change corresponds to a K-algebra map A → ℂ.
Its projection has prime ideal ker x. Unramifiedness can be checked there
since relative differentials commute with base change and extension of
residue fields is faithful. Algebraicity over K is K-rationality since K
is algebraically closed. The two charts also cover the value at infinity.
-/

namespace OMA.S_mo_95638_c2

open Polynomial

noncomputable abbrev K := algebraicClosure ℚ ℂ


theorem main : ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] [Algebra K[X] A] [IsScalarTower K K[X] A]
    [Algebra.IsAlgebraic K[X] (Localization.AtPrime (⊥ : Ideal A))]
    (x : A →ₐ[K] ℂ), ¬ @Algebra.IsUnramifiedAt K[X] A _ _ _ (RingHom.ker x.toRingHom) (RingHom.ker_isPrime x.toRingHom) →
    IsAlgebraic K (x (algebraMap K[X] A X)) := by
  sorry

end OMA.S_mo_95638_c2
