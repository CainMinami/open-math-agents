-- corrects: mo-257897
import Mathlib

/-!
Spectrum of perturbed differential operators, https://mathoverflow.net/questions/257897
Credit: @pankajarm
Constant coefficient κ > 0 on Ω = (0, π) in dimension one with Dirichlet conditions: u is an eigenfunction
of L u = -(κ u')' with eigenvalue a if u is twice differentiable on ℝ, κ u'' = -a u on ℝ, u(0) = u(π) = 0
and u ≠ 0 somewhere in (0, π). Proved: sin(m x) is an eigenfunction for κ m² (m ≥ 1), and every eigenpair
has a = κ m² for some m ≥ 1 and u = c · sin(m x). This is a partial answer to (i) for constant κ in one
dimension; variable coefficients, d > 1, general domains and the convergence question (ii) are not covered.
-/

namespace OMA.S_mo_257897_c2

/-- `u` is a Dirichlet eigenfunction of `-(κ u')'` on `(0, π)` with eigenvalue `a`. -/
def IsEigen (κ a : ℝ) (u : ℝ → ℝ) : Prop :=
  Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧ (∀ x, κ * deriv (deriv u) x = -(a * u x)) ∧
    u 0 = 0 ∧ u Real.pi = 0 ∧ ∃ x ∈ Set.Ioo 0 Real.pi, u x ≠ 0

theorem main : ∀ κ : ℝ, 0 < κ →
    (∀ m : ℕ, 0 < m → IsEigen κ (κ * m ^ 2) fun x => Real.sin (m * x)) ∧
    ∀ (a : ℝ) (u : ℝ → ℝ), IsEigen κ a u →
      ∃ m : ℕ, 0 < m ∧ a = κ * m ^ 2 ∧ ∃ c : ℝ, ∀ x, u x = c * Real.sin (m * x) := by sorry

end OMA.S_mo_257897_c2
