-- corrects: mo-476999
import Mathlib

namespace OMA.S_mo_476999_c2

open IsLocalRing AdicCompletion

/-!
For a compatible sequence of residues, suppose some power vanishes modulo
each radical ideal at every precision. The exponent may depend on the ideal.
Openness is equivalent to the existence of a single exponent giving vanishing
modulo the intersection at every precision, with the intersection taken in A
before reducing modulo powers of the maximal ideal.
-/
theorem main : ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsOpenMap (PrimeSpectrum.comap
      (algebraMap A (AdicCompletion (maximalIdeal A) A))) ↔
    ∀ (ι : Type) (J : ι → Ideal A), (∀ i, (J i).IsRadical) →
      ∀ x : AdicCauchySequence (maximalIdeal A) A,
        (∀ i, ∃ k : ℕ, ∀ n : ℕ, (x n) ^ k ∈ J i ⊔ (maximalIdeal A) ^ n) →
        ∃ k : ℕ, ∀ n : ℕ, (x n) ^ k ∈ (⨅ i, J i) ⊔ (maximalIdeal A) ^ n := by sorry

end OMA.S_mo_476999_c2
