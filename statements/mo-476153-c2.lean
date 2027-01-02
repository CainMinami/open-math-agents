-- corrects: mo-476153
import Mathlib

namespace OMA.S_mo_476153_c2

/--
MathOverflow 476153, "A C*-algebra with the bidual B(H)"
(https://mathoverflow.net/questions/476153).

Let `H` be a separable Hilbert space and let `A` be a non-unital C*-subalgebra of `B(H)`
such that the second dual `A**` is isomorphic to `B(H)`. Does `A` coincide with the ideal
`K(H)` of compact operators?

The author clarifies in comment 1237974 that coincidence means isometric
isomorphism. Use complex Banach space isometries for both comparisons.
The concluding map need not be the inclusion. Its range is exactly K(H).
Non-unital means that A has no internal two-sided identity.
-/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H]
      (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)),
      IsClosed (A : Set (H →L[ℂ] H)) →
      (¬ ∃ e : A, ∀ a : A, e * a = a ∧ a * e = a) →
      (letI : SeminormedAddCommGroup (A →L[ℂ] ℂ) := inferInstance
       letI : NormedSpace ℂ (A →L[ℂ] ℂ) := inferInstance
       Nonempty (((A →L[ℂ] ℂ) →L[ℂ] ℂ) ≃ₗᵢ[ℂ] (H →L[ℂ] H))) →
      ∃ T : A →ₗᵢ[ℂ] (H →L[ℂ] H),
        Set.range T = {K : H →L[ℂ] H | IsCompactOperator K} := by
  sorry

end OMA.S_mo_476153_c2
