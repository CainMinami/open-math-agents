-- corrects: mo-380413
import Mathlib

/-!
Does every sequence of deformation of singularities eventually become equisingular?, https://mathoverflow.net/questions/380413
Credit: @pankajarm
This is a partial answer: `main` proves yes for finite flat families over discrete valuation rings of residue
characteristic zero, that is, for singularities of dimension zero; positive-dimensional singularities are not covered.
The family over `R i` is `Spec (A i)` with `A i` finite and flat over `R i`. The generic fibre of each family is
isomorphic to the special fibre of the next one by a ring isomorphism lying over an isomorphism of their base fields.
Here `Spec` of the reduced ring `A i / nilradical` plays the role of the resolution, and equisingular means that it is
étale (smooth of relative dimension zero) over `R i`. The proof follows the pattern of Will Sawin's comment: an integer
invariant of the fibres, here the degree of the reduced fibre, is monotone and bounded along the sequence, and it is
constant in a family only if the family is equisingular.
-/

namespace OMA.S_mo_380413_c2

open TensorProduct IsLocalRing

/-- The special fibre of `Spec A → Spec R`, as a ring. -/
abbrev SpecialFibre (R A : Type) [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A] : Type :=
  ResidueField R ⊗[R] A

/-- The generic fibre of `Spec A → Spec R`, as a ring. -/
abbrev GenericFibre (R A : Type) [CommRing R] [IsDomain R] [CommRing A] [Algebra R A] : Type :=
  FractionRing R ⊗[R] A

/-- The reduced family is étale over the base. -/
def IsEquisingular (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Prop :=
  Algebra.Etale R (A ⧸ nilradical A)

theorem main :
    ∀ (R A : ℕ → Type) [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
      [∀ i, IsDiscreteValuationRing (R i)] [∀ i, CharZero (ResidueField (R i))]
      [∀ i, CommRing (A i)] [∀ i, Algebra (R i) (A i)]
      [∀ i, Module.Finite (R i) (A i)] [∀ i, Module.Flat (R i) (A i)],
      (∀ i, ∃ (σ : FractionRing (R i) ≃+* ResidueField (R (i + 1)))
          (φ : GenericFibre (R i) (A i) ≃+* SpecialFibre (R (i + 1)) (A (i + 1))),
          ∀ x, φ (algebraMap _ _ x) = algebraMap _ _ (σ x)) →
        ∃ N, ∀ i, N ≤ i → IsEquisingular (R i) (A i) := by sorry

end OMA.S_mo_380413_c2
