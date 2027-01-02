-- corrects: oeis-a389535
import Mathlib

/-!
OEIS A389535, https://oeis.org/A389535, formulas (1) and (7).
We strengthen (7) by lifting the congruence through the normalized series A.
The two arguments of A themselves agree modulo 5. This additional conclusion
depends on the defining functional equation. Mapping to (ℤ/5ℤ)⟦X⟧ reduces
every coefficient, and expand 5 substitutes X^5.
-/

namespace OMA.S_oeis_a389535_c2

open PowerSeries

theorem main :
    ∀ A : PowerSeries ℤ, coeff 0 A = 0 → coeff 1 A = 1 →
      subst (X * A ^ 4 + X * A ^ 5) A = A ^ 5 →
      PowerSeries.map (Int.castRingHom (ZMod 5)) (A ^ 5) =
        PowerSeries.map (Int.castRingHom (ZMod 5)) (expand 5 (by decide) A) ∧
      PowerSeries.map (Int.castRingHom (ZMod 5)) (X * A ^ 4 + X * A ^ 5) =
        X ^ 5 := by
  sorry

end OMA.S_oeis_a389535_c2
