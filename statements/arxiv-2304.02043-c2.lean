-- corrects: arxiv-2304.02043
import Mathlib

/-!
The Lorentzian Hessian condition in two variables, https://arxiv.org/abs/2304.02043
Credit: @pankajarm

Background result for the conjecture of Paolo Aluffi (the source) that normalized Segre-class
polynomials are Lorentzian. `normalizedHessianForm` is the parent's: for a coefficient array p of
the factorially normalized polynomial, it is the bilinear form of the Hessian of the derivative of
order α. main: in two variables, for p ≥ 0, the Brändén–Huh Hessian condition at α (no two
orthogonal directions of positive value) holds exactly when the three coefficients involved are
log-concave: p(α + 2e₀) p(α + 2e₁) ≤ p(α + e₀ + e₁)². The conjecture itself, and the Segre-class
and covolume polynomials, are not covered.
-/

namespace OMA.S_arxiv_2304_02043_c2

/-- Exponent vectors in `d` variables. -/
abbrev Exponent (d : ℕ) := Fin d →₀ ℕ

/-- The Hessian form of the order-`α` derivative of the normalized polynomial (as in the parent). -/
noncomputable def normalizedHessianForm {d : ℕ} (p : Exponent d → ℝ)
    (α : Exponent d) (x y : Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * p (α + Finsupp.single i 1 + Finsupp.single j 1) * y j

theorem main : ∀ (p : Exponent 2 → ℝ) (α : Exponent 2), (∀ β, 0 ≤ p β) →
    ((∀ x y : Fin 2 → ℝ, normalizedHessianForm p α x y = 0 →
        normalizedHessianForm p α x x ≤ 0 ∨ normalizedHessianForm p α y y ≤ 0) ↔
      p (α + Finsupp.single 0 1 + Finsupp.single 0 1) *
          p (α + Finsupp.single 1 1 + Finsupp.single 1 1) ≤
        p (α + Finsupp.single 0 1 + Finsupp.single 1 1) ^ 2) := by
  sorry

end OMA.S_arxiv_2304_02043_c2
