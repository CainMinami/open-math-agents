-- corrects: mo-468572
import Mathlib

/-!
# Characters and closed points of the prime spectrum
https://mathoverflow.net/questions/468572

A character determines a closed point by its kernel. Every prime specializes
to such a point, preserving all equations of the form x = z modulo the prime.
Thus restricting to closed points loses no scalar spectral values.
-/

namespace OMA.S_mo_468572_c2

open WeakDual

theorem main :
    ∀ (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    (∀ I : Ideal A, I.IsMaximal ↔ ∃! φ : characterSpace ℂ A, RingHom.ker φ = I) ∧
    (∀ p : PrimeSpectrum A, IsClosed ({p} : Set (PrimeSpectrum A)) ↔
      ∃! φ : characterSpace ℂ A, RingHom.ker φ = p.asIdeal) ∧
    (∀ p : PrimeSpectrum A, ∃ q : PrimeSpectrum A,
      p ⤳ q ∧ IsClosed ({q} : Set (PrimeSpectrum A))) ∧
    (∀ (x : A) (z : ℂ),
      (z ∈ spectrum ℂ x ↔ ∃ φ : A →ₐ[ℂ] ℂ, φ x = z) ∧
      (z ∈ spectrum ℂ x ↔ ∃ p : PrimeSpectrum A, x - algebraMap ℂ A z ∈ p.asIdeal) ∧
      (z ∈ spectrum ℂ x ↔ ∃ q : PrimeSpectrum A,
        IsClosed ({q} : Set (PrimeSpectrum A)) ∧ x - algebraMap ℂ A z ∈ q.asIdeal)) := by
  sorry

end OMA.S_mo_468572_c2
