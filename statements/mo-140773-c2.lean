-- corrects: mo-140773
import Mathlib

/-!
# Salem and Perron polynomials
Source: https://mathoverflow.net/questions/140773
Adapted from mo-140773 by @Aryan-Poonacha.
The Perron minimal polynomial is taken up to sign. Both choices have
the same complex roots. The counterexample uses n = 1 and also satisfies
P(0) ≠ 0 and P(1) < 0.
-/
namespace OMA.S_mo_140773_c2

theorem main :
    ¬ (∀ (P Q : Polynomial ℤ) (n : ℕ),
      (1 - Polynomial.X) * Q = Polynomial.X ^ n * P - P.reverse →
      (∃ a : ℝ, 1 < a ∧ IsIntegral ℤ a ∧ Q = minpoly ℤ a ∧
        (∀ z : ℂ, Q.eval₂ (Int.castRingHom ℂ) z = 0 →
          z ≠ (a : ℂ) → ‖z‖ ≤ 1) ∧
        (∃ z : ℂ, Q.eval₂ (Int.castRingHom ℂ) z = 0 ∧ ‖z‖ = 1)) →
      ∃ b : ℝ, 1 < b ∧ IsIntegral ℤ b ∧ (P = minpoly ℤ b ∨ -P = minpoly ℤ b) ∧
        ∀ z : ℂ, P.eval₂ (Int.castRingHom ℂ) z = 0 →
          z ≠ (b : ℂ) → ‖z‖ < b) := by
  sorry

end OMA.S_mo_140773_c2
