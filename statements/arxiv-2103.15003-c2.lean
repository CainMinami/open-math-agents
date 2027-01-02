-- corrects: arxiv-2103.15003
import Mathlib

/-!
# Pointwise convergence and the maximal bound for data with integrable Fourier transform

Source: https://arxiv.org/abs/2103.15003
Credit: @pankajarm; Chen An, Rena Chu and Lillian B. Pierce, who study the degree-`k` analogue of
the Schrödinger maximal operator and Carleson's pointwise convergence question.

This is a partial answer: the easy high-regularity regime. For any measurable real phase `P` on
`ℝⁿ` (for instance a degree-`k` polynomial, or `|ξ|²`), and initial data given by an integrable
Fourier transform `g` (which includes `H^s` data with `s > n/2`), the solution
`u(t, x) = ∫ g(ξ) exp(i (x·ξ + t P(ξ))) dξ` satisfies the maximal bound `|u(t, x)| ≤ ‖g‖₁` for all
`t, x`, and `u(t, x) → u(0, x)` as `t → 0` at every point `x`. The minimal regularity `s` (the
actual question, below `n/2`) is not covered.
-/

namespace OMA.S_arxiv_2103_15003_c2

open MeasureTheory Filter Topology

/-- The solution operator with phase `P`, applied to data with Fourier transform `g`. -/
noncomputable def sol {n : ℕ} (P : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → ℂ) (t : ℝ)
    (x : Fin n → ℝ) : ℂ :=
  ∫ ξ, g ξ * Complex.exp (((x ⬝ᵥ ξ + t * P ξ : ℝ) : ℂ) * Complex.I)

theorem main : ∀ (n : ℕ) (P : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → ℂ),
    Measurable P → Integrable g →
    (∀ t x, ‖sol P g t x‖ ≤ ∫ ξ, ‖g ξ‖) ∧
    (∀ x, Tendsto (fun t => sol P g t x) (𝓝 0) (𝓝 (sol P g 0 x))) := by sorry

end OMA.S_arxiv_2103_15003_c2
