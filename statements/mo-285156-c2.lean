-- corrects: mo-285156
import Mathlib

/-!
MathOverflow 285156. We ask the invariance question in affine coordinates.
Over an algebraically closed field k, let Y = Spec A be integral with function
field K and let S = Spec B be connected. A monic polynomial of positive degree
over A ⊗ B with a Bézout identity against its derivative presents a finite
étale surjection onto Y × S. Pullback along a geometric k-point specializes
the B coefficients. We use the Galois group of the splitting field at the
generic point of Y (monodromy), also for disconnected fibres. A negative
answer already for these covers disproves invariance in general.
-/

namespace OMA.S_mo_285156_c2
open Polynomial
open scoped TensorProduct

noncomputable def fibre {k A B : Type} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (K : Type) [Field K] [Algebra A K]
    (P : Polynomial (A ⊗[k] B)) (s : B →ₐ[k] k) : K[X] :=
  (P.map (Algebra.TensorProduct.lift (AlgHom.id k A)
    ((Algebra.ofId k A).comp s) (fun _ _ => Commute.all _ _)).toRingHom).map
      (algebraMap A K)

theorem main :
    ∀ (k A B K : Type) [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A]
      [CommRing B] [Algebra k A] [Algebra k B] [Field K] [Algebra A K]
      [IsFractionRing A K], ConnectedSpace (PrimeSpectrum B) →
      ∀ P : Polynomial (A ⊗[k] B), P.Monic → 0 < P.natDegree → P.Separable →
      ∀ s t : B →ₐ[k] k, Nonempty ((fibre K P s).Gal ≃* (fibre K P t).Gal) := by
  sorry

end OMA.S_mo_285156_c2
