-- corrects: mo-262248
import Mathlib

/-!
Special unitary groups over affine complex algebras.
https://mathoverflow.net/questions/262248

We use the functor of points, including nonreduced test algebras. The involution
fixes the test algebra and acts only on R. The Gram matrix is unimodular.
An integral ind-affine presentation is an increasing union of integral affine
schemes along closed immersions. Each stage is given by its universal matrix.
-/

namespace OMA.S_mo_262248_c2

noncomputable section
open scoped TensorProduct

variable {R A B : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]
  [CommRing B] [Algebra ℂ B] {n : ℕ}

def specialize (f : A →ₐ[ℂ] B) (M : Matrix (Fin n) (Fin n) (A ⊗[ℂ] R)) :=
  M.map (Algebra.TensorProduct.map f (AlgHom.id ℂ R))

def IsSU (σ : R →ₐ[ℂ] R) (J : Matrix (Fin n) (Fin n) R)
    (M : Matrix (Fin n) (Fin n) (A ⊗[ℂ] R)) : Prop :=
  let H := J.map (Algebra.TensorProduct.includeRight : R →ₐ[ℂ] A ⊗[ℂ] R)
  M.det = 1 ∧ (M.map (Algebra.TensorProduct.map (AlgHom.id ℂ A) σ)).transpose * H * M = H

structure IntegralPresentation (σ : R →ₐ[ℂ] R) (J : Matrix (Fin n) (Fin n) R) where
  coord : ℕ → Type
  [ringCoord : ∀ i, CommRing (coord i)]
  [algCoord : ∀ i, Algebra ℂ (coord i)]
  domain : ∀ i, IsDomain (coord i)
  finite : ∀ i, Algebra.FiniteType ℂ (coord i)
  point : ∀ i, Matrix (Fin n) (Fin n) (coord i ⊗[ℂ] R)
  valid : ∀ i, IsSU σ J (point i)
  closedStep : ∀ i, ∃ f : coord (i+1) →ₐ[ℂ] coord i,
    Function.Surjective f ∧ specialize f (point (i+1)) = point i
  embedding : ∀ i (T : Type) [CommRing T] [Algebra ℂ T],
    Function.Injective (fun f : coord i →ₐ[ℂ] T => specialize f (point i))
  covers : ∀ (T : Type) [CommRing T] [Algebra ℂ T]
    (M : Matrix (Fin n) (Fin n) (T ⊗[ℂ] R)), IsSU σ J M →
      ∃ i, ∃ f : coord i →ₐ[ℂ] T, specialize f (point i) = M

theorem main : ∀ (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (σ : R →ₐ[ℂ] R), Function.Involutive σ →
    ∀ (n : ℕ), 0 < n → ∀ J : Matrix (Fin n) (Fin n) R,
    J.map σ = J.transpose → IsUnit J.det → Nonempty (IntegralPresentation σ J) := by
  sorry

end
end OMA.S_mo_262248_c2
