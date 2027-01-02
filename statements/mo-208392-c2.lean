-- corrects: mo-208392
import Mathlib

/-!
Root-theoretic formulation of characteristic polynomial, https://mathoverflow.net/questions/208392
Credit: @pankajarm
Background result, not an answer. For any finite root pairing `P` (any type, over any nontrivial commutative ring),
the "root characteristic polynomial" `χ_y(t) = ∏_α (t - α(y))`, the product over all roots `α` viewed as
linear functions on the coweight space `N`, is monic of degree `#roots` and unchanged when `y` is moved
by any finite product of coreflections (the Weyl group action on `N`). So its coefficients are Weyl-invariant functions of `y`
defined from the root datum alone. It is not shown that they are polynomial generators of degrees
`d_i`, nor that they give the characteristic polynomial coefficients in type A; the question is not covered.
-/

namespace OMA.S_mo_208392_c2

open Polynomial

/-- `χ_y(t) = ∏_α (t - α(y))` over all roots `α` of `P`, for `y` in the coweight space. -/
noncomputable def rootCharpoly {ι R M N : Type} [Fintype ι] [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (y : N) : R[X] :=
  ∏ j, (X - C (P.toLinearMap (P.root j) y))

theorem main :
    ∀ (ι R M N : Type) [Fintype ι] [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M]
      [AddCommGroup N] [Module R N] (P : RootPairing ι R M N),
      (∀ y : N, (rootCharpoly P y).Monic ∧ (rootCharpoly P y).natDegree = Fintype.card ι) ∧
      ∀ (l : List ι) (y : N),
        rootCharpoly P (l.foldr (fun i z => P.coreflection i z) y) = rootCharpoly P y := by
  sorry

end OMA.S_mo_208392_c2
