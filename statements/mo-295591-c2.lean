-- corrects: mo-295591
import Mathlib

/-!
Optimal control of SDEs, https://mathoverflow.net/questions/295591
Credit: @pankajarm
In the question `Y` solves the pathwise ODE `Y' = b(X, Y, u)` (no noise) and the cost is
`∫_0^∞ Y dt`. `main` proves: if along a path `Y(0) = y₀ ≥ 0` and `-C·Y ≤ Y' ≤ -c·Y` on `[0, ∞)`
with `0 < c ≤ C`, then `y₀ e^{-Ct} ≤ Y t ≤ y₀ e^{-ct}` and `y₀/C ≤ ∫_0^∞ Y ≤ y₀/c`. Applied
pathwise, this makes the infinite-horizon cost finite for every control and every noise path when
`c·y ≤ -b(x, y, u) ≤ C·y`. Background result: the optimal control itself and the correctness of
the proposed Hamiltonian/Kolmogorov set-up are not covered.
-/

namespace OMA.S_mo_295591_c2

open MeasureTheory Set

theorem main : ∀ (Y g : ℝ → ℝ) (c C y₀ : ℝ), 0 < c → c ≤ C → 0 ≤ y₀ → Y 0 = y₀ →
    (∀ t, 0 ≤ t → HasDerivAt Y (g t) t) →
    (∀ t, 0 ≤ t → -C * Y t ≤ g t ∧ g t ≤ -c * Y t) →
    (∀ t, 0 ≤ t → y₀ * Real.exp (-C * t) ≤ Y t ∧ Y t ≤ y₀ * Real.exp (-c * t)) ∧
    ENNReal.ofReal (y₀ / C) ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Y t) ∧
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Y t) ≤ ENNReal.ofReal (y₀ / c) := by sorry

end OMA.S_mo_295591_c2
