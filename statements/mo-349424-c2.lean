-- corrects: mo-349424
import Mathlib

/-!
# A converse to Gallagher's inequality for nonnegative coefficients

MathOverflow 349424 (Mayank Pandey) asks for a reverse estimate allowing
restrictions on the coefficients or the parameters. For nonnegative real
coefficients of arbitrary finite support the bound is uniform in both
the support and the arc radius. No lower bound on the radius is needed.
-/

namespace OMA.S_mo_349424_c2

noncomputable def arcMean (N : ℕ) (a : Fin N → ℝ) (δ : ℝ) : ℝ :=
  ∫ θ in -δ..δ, ‖∑ n : Fin N, (a n : ℂ) *
    Complex.exp (Complex.I * ↑(2 * Real.pi * (n.val : ℝ) * θ))‖ ^ 2

noncomputable def shortMean (N : ℕ) (a : Fin N → ℝ) (δ : ℝ) : ℝ :=
  ∫ x : ℝ, (δ * ∑ n : Fin N,
    if x ≤ (n.val : ℝ) ∧ (n.val : ℝ) ≤ x + (2 * δ)⁻¹ then a n else 0) ^ 2

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (a : Fin N → ℝ), (∀ n, 0 ≤ a n) →
      ∀ δ : ℝ, 0 < δ → shortMean N a δ ≤ C * arcMean N a δ := by sorry

end OMA.S_mo_349424_c2
