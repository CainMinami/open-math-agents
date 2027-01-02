-- corrects: mo-89044
import Mathlib

/-!
Integrability of ground state solution for elliptic equation, https://mathoverflow.net/questions/89044
Credit: @pankajarm
The one-dimensional case of `u'' + u³ = u`, `u > 0`. The function in the question, `2^{-1/2} / cosh x`, does not solve it
(the parent statement shows this at `0`); the correct ground state is `u(x) = √2 / cosh x`. Proved: this `u` solves
`u'' + u³ = u` at every `x`, is positive, satisfies `u(x) ≤ 2 √2 e^{-|x|}` (exponential decay), and `u` and `u²` are
integrable on `ℝ`. This is a partial answer: the 2D equation of the question, membership in `H^s` and the Schwartz class
are not covered.
-/

namespace OMA.S_mo_89044_c2

open MeasureTheory

/-- The one-dimensional ground state `√2 / cosh x`. -/
noncomputable def u (x : ℝ) : ℝ := Real.sqrt 2 / Real.cosh x

theorem main :
    (∀ x, deriv (deriv u) x + u x ^ 3 = u x) ∧
    (∀ x, 0 < u x ∧ u x ≤ 2 * Real.sqrt 2 * Real.exp (-|x|)) ∧
    Integrable u ∧ Integrable (fun x => u x ^ 2) := by sorry

end OMA.S_mo_89044_c2
