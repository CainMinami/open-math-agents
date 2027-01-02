-- corrects: mo-365781
import Mathlib

/-!
A. C. Biller, MathOverflow 365781, https://mathoverflow.net/questions/365781
A set indexes distinct ideals. A witness to failure of the inclusion at P
belongs to every other member of the family but lies outside P.
The characterization is finiteness of the minimal primes over every ideal.
-/
namespace OMA.S_mo_365781_c2

def exceptions {R : Type} [CommRing R] (s : Set (Ideal R)) : Set (Ideal R) :=
  {P | P ∈ s ∧ ∃ x : R, x ∉ P ∧ ∀ Q ∈ s, Q ≠ P → x ∈ Q}

theorem main : ∀ (R : Type) [CommRing R],
    (∀ s : Set (Ideal R), (∀ P ∈ s, P.IsPrime) → s.Infinite → (exceptions s).Finite) ↔
      ∀ I : Ideal R, I.minimalPrimes.Finite := by sorry

end OMA.S_mo_365781_c2
