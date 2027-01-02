-- corrects: mo-430375
import Mathlib

/-!
High-dimensional uniform distribution, https://mathoverflow.net/questions/430375
Credit: @pankajarm
Background result on why the Gibbs heuristic breaks for the constraints `x²`, `x³` on `ℝ`:
`x ↦ exp (a x² + b x³)` is Lebesgue integrable on `ℝ` if and only if `b = 0` and `a < 0`, so
for `b ≠ 0` there is no density `∝ exp (a x² + b x³)`, as the question says. This is not an
answer to the question: the limit law of the uniform distribution on the shell is not covered.
-/

namespace OMA.S_mo_430375_c2

open MeasureTheory

theorem main : ∀ a b : ℝ,
    Integrable (fun x : ℝ => Real.exp (a * x ^ 2 + b * x ^ 3)) ↔ (b = 0 ∧ a < 0) := by sorry

end OMA.S_mo_430375_c2
