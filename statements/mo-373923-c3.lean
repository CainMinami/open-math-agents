-- corrects: mo-373923-c2
import Mathlib

/-!
https://mathoverflow.net/questions/373923

Does every proper ideal of a regular local ring with height strictly greater than
`h` contain a prime ideal of height `h`? The prime-ideal case leaves open
containment in non-prime ideals. The strict height bound is the one in the
question. Properness excludes the unit ideal, whose height is infinite
because no prime ideal contains it. No restriction is imposed on the
characteristic or completeness of the ring.
-/

namespace OMA.S_mo_373923_c3

theorem main : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] (I : Ideal R),
    I ≠ ⊤ → ∀ h : ℕ, (h : ℕ∞) < I.height →
    ∃ P : Ideal R, P.IsPrime ∧ P.height = h ∧ P ≤ I := by
  sorry

end OMA.S_mo_373923_c3
