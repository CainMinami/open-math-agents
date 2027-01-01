-- corrects: mo-403515
import Mathlib

/-!
Periodic functions on groups, https://mathoverflow.net/questions/403515
Credit: @pankajarm
Worked example of the question's remark that multiplicatively periodic functions on `(0, ∞)`
solve Euler ODEs. For `b ≠ 0`, `f x = cos (b log x)` solves `x² f'' + x f' + b² f = 0` on
`x > 0`, and its multiplicative periods are exactly the `ω = exp (2πk / b)`, `k ∈ ℤ`.
Background result: the reference request (theory over `GL(2, ℝ)` etc.) is not covered.
-/

namespace OMA.S_mo_403515_c2

theorem main : ∀ b : ℝ, b ≠ 0 →
    (∀ x : ℝ, 0 < x →
      x ^ 2 * deriv (deriv fun y => Real.cos (b * Real.log y)) x
        + x * deriv (fun y => Real.cos (b * Real.log y)) x
        + b ^ 2 * Real.cos (b * Real.log x) = 0) ∧
    (∀ ω : ℝ, 0 < ω →
      ((∀ x : ℝ, 0 < x → Real.cos (b * Real.log (ω * x)) = Real.cos (b * Real.log x)) ↔
        ∃ k : ℤ, ω = Real.exp (2 * Real.pi * k / b))) := by sorry

end OMA.S_mo_403515_c2
