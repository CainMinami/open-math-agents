-- corrects: mo-185665
import Mathlib

open Filter
open scoped Topology

namespace OMA.S_mo_185665_c2

/-- MathOverflow 185665. For every real C, construct a positive classical solution
on an exterior interval. The boundary condition is β = W/r² → 1 as in Eq. (24)
of Fromholz, Poisson and Will. We also specify a parametric representation. -/
theorem main : ∀ C : ℝ, ∃ (R : ℝ) (W t : ℝ → ℝ), 0 < R ∧
    (∀ r > R, 0 < t r ∧ r = t r - C / (6 * t r ^ 2) ∧
      W r = t r ^ 2 + C / (3 * t r) ∧ 0 < W r ∧
      DifferentiableAt ℝ W r ∧ DifferentiableAt ℝ (deriv W) r ∧
      deriv (deriv W) r - deriv W r / r = C / W r ^ 2 * deriv W r) ∧
    Tendsto (fun r => W r / r ^ 2) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_185665_c2
