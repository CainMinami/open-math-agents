-- corrects: mo-373923
import Mathlib

/-!
Do ideals in regular local rings contain prime ideals of smaller heights?, https://mathoverflow.net/questions/373923
Credit: @pankajarm
This is a partial answer: it settles the case where the ideal `I` is prime (the case discussed in
the MO comments). If `I` is a prime ideal of a regular local ring `R` and `h ≤ height I`, then `I`
contains a prime of height exactly `h`. (The argument only uses that `R` is Noetherian local, so
`height I` is finite.) The case of a non-prime proper ideal `I`, which is the actual question, is not
covered. Regular local rings are Mathlib's `IsRegularLocalRing`, heights are `Ideal.height`.
-/

namespace OMA.S_mo_373923_c2

theorem main : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] (I : Ideal R), I.IsPrime →
    ∀ h : ℕ, (h : ℕ∞) ≤ I.height → ∃ P : Ideal R, P.IsPrime ∧ P.height = h ∧ P ≤ I := by
  sorry

end OMA.S_mo_373923_c2
