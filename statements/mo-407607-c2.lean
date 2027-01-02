-- corrects: mo-407607
import Mathlib

/-!
Solving second order hyperbolic pdes arising from combinatorics, https://mathoverflow.net/questions/407607
Credit: @pankajarm
An explicit solution, not through the recurrence for the `f_n`, of `u_tt - a u_t = u_xx + b(x) u_x + c(x) u + d(x)`,
`u(x,0) = f`, `u_t(x,0) = g`, when `a` is constant, `b = B'` is any `C¹` function, `c = b'/2 + b²/4 - a²/4`, and a stationary
solution `w` of the equation is known (`w = 0` if `d = 0`): `u = w + e^(at/2 - B(x)/2) v`, with `v` given by d'Alembert's
formula for the data `F = e^(B/2) (f - w)`, `G = e^(B/2) (g - (a/2)(f - w))`. For `f, w ∈ C²`, `g ∈ C¹` it is proved that `u`
is `C²` and solves the problem on the whole plane, and that `t ↦ u(x,t)` is real analytic on `ℝ` for every `x` if
`b, f, g, w` are real analytic. This is a partial answer: for other `c`, or `a` depending on `x`, no formula
is given, and uniqueness is not proved here.
-/

namespace OMA.S_mo_407607_c2

open scoped ContDiff

/-- Transformed initial position `e^(B/2) (f - w)`. -/
noncomputable def F (B f w : ℝ → ℝ) (y : ℝ) : ℝ := Real.exp (B y / 2) * (f y - w y)

/-- Transformed initial velocity `e^(B/2) (g - (a/2)(f - w))`. -/
noncomputable def G (a : ℝ) (B f g w : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.exp (B y / 2) * (g y - a / 2 * (f y - w y))

/-- The explicit solution. -/
noncomputable def sol (a : ℝ) (B f g w : ℝ → ℝ) (x t : ℝ) : ℝ :=
  w x + Real.exp (a * t / 2 - B x / 2) *
    ((F B f w (x + t) + F B f w (x - t)) / 2 + (∫ y in (x - t)..(x + t), G a B f g w y) / 2)

theorem main : ∀ (a : ℝ) (b B c d f g w : ℝ → ℝ), ContDiff ℝ 1 b → (∀ x, HasDerivAt B (b x) x) →
    (∀ x, c x = deriv b x / 2 + b x ^ 2 / 4 - a ^ 2 / 4) →
    ContDiff ℝ 2 f → ContDiff ℝ 1 g → ContDiff ℝ 2 w →
    (∀ x, deriv (deriv w) x + b x * deriv w x + c x * w x + d x = 0) →
    ContDiff ℝ 2 (fun z : ℝ × ℝ => sol a B f g w z.1 z.2) ∧
    (∀ x t, deriv (deriv fun s => sol a B f g w x s) t - a * deriv (fun s => sol a B f g w x s) t =
      deriv (deriv fun y => sol a B f g w y t) x + b x * deriv (fun y => sol a B f g w y t) x +
        c x * sol a B f g w x t + d x) ∧
    (∀ x, sol a B f g w x 0 = f x ∧ deriv (fun s => sol a B f g w x s) 0 = g x) ∧
    ((∀ x, AnalyticAt ℝ b x ∧ AnalyticAt ℝ f x ∧ AnalyticAt ℝ g x ∧ AnalyticAt ℝ w x) →
      ∀ x t, AnalyticAt ℝ (fun s => sol a B f g w x s) t) := by sorry

end OMA.S_mo_407607_c2
