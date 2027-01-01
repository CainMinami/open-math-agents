-- corrects: mo-406448
import Mathlib

/-!
For MathOverflow 406448, give an explicit upper bound independent of the
distance of either real part from zero. It is uniform for comparable moduli.
-/
namespace OMA.S_mo_406448_c2

open Complex

theorem main : ∀ s z : ℂ, 0 < s.re → s.re < 1 → 0 < z.re → z.re < 1 →
    10 < s.im → 10 < z.im →
    ‖Gamma s * Gamma z / Gamma (s + z)‖ ≤
      (21 / 20 : ℝ) * (‖s‖ + ‖z‖)^2 / (‖s‖ * ‖z‖) := by sorry

end OMA.S_mo_406448_c2
