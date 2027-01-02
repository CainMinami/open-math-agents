-- corrects: mo-128072
import Mathlib

/-!
MathOverflow 128072. A countable coefficient characterization.
Use the sup norm on real coordinate space. For each integer outer radius
the rational samples in the open shell must satisfy a common positive
rational margin. Each test is linear in the coefficients, with rational
weights. No finite decision procedure is asserted.
-/

namespace OMA.S_mo_128072_c2

open Bornology MvPolynomial

theorem main : ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ),
    IsBounded {x : Fin n → ℝ | eval x p ≤ 0} ↔
    ∃ N : ℕ, ∀ M : ℕ, ∃ δ : ℚ, 0 < δ ∧
      ∀ q : Fin n → ℚ, (N : ℝ) < ‖fun i => (q i : ℝ)‖ →
        ‖fun i => (q i : ℝ)‖ < (M : ℝ) →
        (δ : ℝ) ≤ ∑ d ∈ p.support, p.coeff d *
          ∏ i : Fin n, (q i : ℝ) ^ d i := by
  sorry

end OMA.S_mo_128072_c2
