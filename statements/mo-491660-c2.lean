-- corrects: mo-491660
import Mathlib

/-!
Rationality and stable rationality in first-order logic, https://mathoverflow.net/questions/491660
Credit: @pankajarm
Background towards Question 2: one uniform sentence of the language of rings that distinguishes K from K(x).
Let φ be Mathlib's sentence `genericMonicPolyHasRoot 2`, "every monic quadratic has a root". Proved, for every field K: φ fails in the
rational function field K(x), because x is not a square. For K algebraically closed (the fields of the question),
φ holds in K, so this one sentence separates K from K(x) and the two are not elementarily equivalent (each field is
a structure for the language of rings in the standard way, `FirstOrder.Ring.compatibleRingOfRing`).
Sentences that recognise K(x₁, ..., xₙ), or stable rationality, among all finitely
generated extensions are not covered.
-/

namespace OMA.S_mo_491660_c2

open FirstOrder

theorem main : ∀ (K : Type) [Field K],
    (letI := Ring.compatibleRingOfRing (RatFunc K)
     ¬ (RatFunc K ⊨ Field.genericMonicPolyHasRoot 2)) ∧
    (IsAlgClosed K →
      letI := Ring.compatibleRingOfRing K
      K ⊨ Field.genericMonicPolyHasRoot 2) ∧
    (IsAlgClosed K →
      letI := Ring.compatibleRingOfRing K
      letI := Ring.compatibleRingOfRing (RatFunc K)
      ¬ Language.ElementarilyEquivalent Language.ring K (RatFunc K)) := by
  sorry

end OMA.S_mo_491660_c2
