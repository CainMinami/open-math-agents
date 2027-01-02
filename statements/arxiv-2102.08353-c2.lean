-- corrects: arxiv-2102.08353
import Mathlib

/-!
# Polynomial spectrum of the linearized rescaled MCF operator along the cylinder axis

Source: https://arxiv.org/abs/2102.08353
Credit: @pankajarm; Gang Zhou (the paper), whose case distinction is by the modes of this operator.

Background result. On the axis variable `y`, the linearization of rescaled mean curvature flow at the
cylinder is `L p = p'' - (y/2) p' + p`, acting here on real polynomials. The Hermite-type polynomials
`1, y, y² - 2, y³ - 6y, y⁴ - 12y² + 12` satisfy `L hⱼ = (1 - j/2) hⱼ`, and every nonzero polynomial
eigenvector of degree `d` has eigenvalue `1 - d/2`; so `y² - 2` (degree 2) is the only neutral direction
and degrees 0, 1 are the only unstable ones. The conjecture that in the remaining degenerate cases a whole
neighbourhood becomes singular is not covered.
-/

namespace OMA.S_arxiv_2102_08353_c2

open Polynomial

/-- `L p = p'' - (y/2) p' + p`. -/
noncomputable def L (p : ℝ[X]) : ℝ[X] :=
  derivative (derivative p) - C (1 / 2) * X * derivative p + p

/-- The Hermite-type polynomials `h₀, …, h₄`. -/
noncomputable def h : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | 2 => X ^ 2 - C 2
  | 3 => X ^ 3 - C 6 * X
  | _ => X ^ 4 - C 12 * X ^ 2 + C 12

theorem main :
    (∀ j : ℕ, j ≤ 4 → L (h j) = C (1 - (j : ℝ) / 2) * h j) ∧
    (∀ p : ℝ[X], ∀ μ : ℝ, p ≠ 0 → L p = C μ * p → μ = 1 - (p.natDegree : ℝ) / 2) := by
  sorry

end OMA.S_arxiv_2102_08353_c2
