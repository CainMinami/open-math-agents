-- corrects: mo-511454
import Mathlib

/-!
MathOverflow 511454. We use the Haar-state formulation of a finite Kac algebra.
The C*-algebra and Hopf algebra share the same complex algebra structure.
In finite dimension the Haar state of a C*-Hopf algebra is faithful and tracial.
See A. Van Daele, The Haar Measure on Finite Quantum Groups, §1 (after Definition 1.4)
and Theorem 2.2.
Its invariance is imposed on the ambient algebra only.
-/

open Bialgebra

namespace OMA.S_mo_511454_c2

/-- The two structures share their operations, including scalar multiplication. -/
class CStarHopfStructure (H : Type) extends CStarAlgebra H, HopfAlgebra ℂ H

/-- A normalized faithful tracial Haar state, with both slice identities. -/
structure IsHaarTrace {H : Type} [Ring H] [HopfAlgebra ℂ H] [StarRing H]
    (h : H →ₗ[ℂ] ℂ) : Prop where
  unit : h 1 = 1
  trace : ∀ a b, h (a * b) = h (b * a)
  hermitian : ∀ a, star (h a) = h (star a)
  pos : ∀ a : H, a ≠ 0 → 0 < (h (star a * a)).re
  right : ∀ a, TensorProduct.rid ℂ H
    (TensorProduct.map (LinearMap.id : H →ₗ[ℂ] H) h (comulAlgHom ℂ H a)) = h a • (1 : H)
  left : ∀ a, TensorProduct.lid ℂ H
    (TensorProduct.map h (LinearMap.id : H →ₗ[ℂ] H) (comulAlgHom ℂ H a)) = h a • (1 : H)

/-- The finite Kac algebra axioms in terms of the Haar trace. -/
structure IsKacAlgebra (H : Type) [CStarHopfStructure H] : Prop where
  finite : Module.Finite ℂ H
  comul_star : ∀ x : H, comulAlgHom ℂ H (star x) = star (comulAlgHom ℂ H x)
  haar : ∃ h : H →ₗ[ℂ] ℂ, IsHaarTrace h

/-- The image condition expresses Δ(K) ⊆ H ⊗ K without any star condition on K. -/
def IsLeftCoidealSubalgebra {H : Type} [Ring H] [HopfAlgebra ℂ H]
    (K : Subalgebra ℂ H) : Prop :=
  ∀ x ∈ K, comulAlgHom ℂ H x ∈
    Set.range (Algebra.TensorProduct.map (AlgHom.id ℂ H) K.val)

theorem main :
    ∀ (H : Type) [CStarHopfStructure H], IsKacAlgebra H →
      ∀ K : Subalgebra ℂ H, IsLeftCoidealSubalgebra K →
        ∀ x ∈ K, star x ∈ K := by
  sorry

end OMA.S_mo_511454_c2
