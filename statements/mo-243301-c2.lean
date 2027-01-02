-- corrects: mo-243301
import Mathlib

/-!
Implicit function theorem and selfadjoint operators, https://mathoverflow.net/questions/243301
Credit: @pankajarm
Partial answer: the bounded case of the linear problem. For a bounded self-adjoint operator `A` on a complex
Hilbert space `H` and any `u₀ ∈ H`, the initial-value problem `u'(t) = i A u(t)`, `u(0) = u₀` (for `t ∈ ℝ`)
has a solution, every solution preserves the norm, and the solution is unique. Not covered: unbounded `A`
defined on a dense subspace (Stone's theorem), and any implicit-function-theorem version or nonlinear extension.
-/

namespace OMA.S_mo_243301_c2

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H), IsSelfAdjoint A → ∀ u₀ : H,
    (∃ u : ℝ → H, u 0 = u₀ ∧ ∀ t, HasDerivAt u (Complex.I • A (u t)) t) ∧
    (∀ u : ℝ → H, (∀ t, HasDerivAt u (Complex.I • A (u t)) t) → ∀ t, ‖u t‖ = ‖u 0‖) ∧
    (∀ u v : ℝ → H, u 0 = u₀ → v 0 = u₀ → (∀ t, HasDerivAt u (Complex.I • A (u t)) t) →
      (∀ t, HasDerivAt v (Complex.I • A (v t)) t) → u = v) := by sorry

end OMA.S_mo_243301_c2
