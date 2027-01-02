-- corrects: mo-424176
import Mathlib

/-!
The equation `Δu = c - h e^u` on a compact manifold, https://mathoverflow.net/questions/424176 (asked by Elio Li)
Credit: @pankajarm
Background result, in dimension 1 only: on the circle `ℝ / 2πℤ` (functions of period `2π`), with `Δu = u''`, a
solution `u` of class `C²` of `u'' = c - h e^u` with continuous `h` satisfies `∫₀^{2π} h e^u = 2π c`; hence for `c > 0`
the function `h` must be positive somewhere. This is the necessary condition recalled in Kazdan's lectures.
Not covered: the case `n ≥ 3` that the question asks about, and any existence result. The earlier formal version only
checked one explicit pair `(u, h)` pointwise.
-/

namespace OMA.S_mo_424176_c2

theorem main : ∀ (c : ℝ) (u h : ℝ → ℝ), ContDiff ℝ 2 u → Continuous h →
    Function.Periodic u (2 * Real.pi) →
    (∀ x, deriv (deriv u) x = c - h x * Real.exp (u x)) →
    (∫ x in (0 : ℝ)..(2 * Real.pi), h x * Real.exp (u x)) = 2 * Real.pi * c ∧
    (0 < c → ∃ x, 0 < h x) := by sorry

end OMA.S_mo_424176_c2
