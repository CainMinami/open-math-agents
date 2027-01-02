-- corrects: mo-467019
import Mathlib

/-!
What 1-forms θ solve Δθ = fθ for a smooth function f?, https://mathoverflow.net/questions/467019
Credit: @pankajarm

Partial answer in dimension one. On the flat line, and on the flat circle (2π-periodic functions), the Hodge Laplacian of
the 1-form u dx is -u'' dx. `main` proves that every smooth, nowhere-vanishing u gives Δθ = fθ for the smooth function
f = -u''/u, which is 2π-periodic when u is; so on the circle S contains every nowhere-vanishing 1-form. It also checks that
u = exp(cos x) on the circle has f = cos x - sin² x, so it is not an eigenform. Manifolds of dimension ≥ 2 are not covered.
-/

namespace OMA.S_mo_467019_c2

open Real
open scoped ContDiff

/-- The coefficient of the one-form `exp (cos x) dx` on the circle. -/
noncomputable def u₀ (x : ℝ) : ℝ := exp (cos x)

theorem main :
    (∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → (∀ x, u x ≠ 0) →
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, -deriv (deriv u) x = f x * u x) ∧
        ((∀ x, u (x + 2 * π) = u x) → ∀ x, f (x + 2 * π) = f x)) ∧
    (ContDiff ℝ ∞ u₀ ∧ (∀ x, u₀ (x + 2 * π) = u₀ x) ∧
      (∀ x, -deriv (deriv u₀) x = (cos x - sin x ^ 2) * u₀ x) ∧
      ¬ ∃ c : ℝ, ∀ x, -deriv (deriv u₀) x = c * u₀ x) := by sorry

end OMA.S_mo_467019_c2
