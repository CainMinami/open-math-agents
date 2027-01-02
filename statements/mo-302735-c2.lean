-- corrects: mo-302735
import Mathlib

/-!
Which rings are the endomorphisms ring of some abelian groups?,
https://mathoverflow.net/questions/302735
Credit: @pankajarm
Answers the question for fields of positive characteristic: a field `K` of prime characteristic
`p` is isomorphic to the endomorphism ring `AddMonoid.End A` of some abelian group `A` if and only
if `K ≅ ZMod p` (so, e.g., no finite field of non-prime order is one). Also `ℚ ≅ End(ℚ)`.
This is a partial answer: fields of characteristic 0 other than `ℚ`, and non-field rings, are not
covered. The argument (a torsion-`p` group is an `𝔽_p`-vector space, and its endomorphism ring
has a non-invertible nonzero element as soon as the dimension exceeds 1) is standard.
-/

namespace OMA.S_mo_302735_c2

/-- `R` is isomorphic to the endomorphism ring of some abelian group. -/
def IsEndRing (R : Type) [Ring R] : Prop :=
  ∃ (A : Type) (_ : AddCommGroup A), Nonempty (R ≃+* AddMonoid.End A)

theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
      IsEndRing K ↔ Nonempty (K ≃+* ZMod p)) ∧ IsEndRing ℚ := by sorry

end OMA.S_mo_302735_c2
