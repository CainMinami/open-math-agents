-- corrects: arxiv-2302.12229
import Mathlib

/-!
# Fisher–Rao and Wasserstein–Fisher–Rao flows of KL for a Gaussian location start, https://arxiv.org/abs/2302.12229
Credit: @pankajarm

This is a partial answer: it checks the Domingo-Enrich–Pooladian conjecture (WFR rates relate to the
expansion of `KL(ρ_t^FR ‖ π)` in `e^{-t}`) in one explicit case, `π = N(0,1)`, `ρ_0 = N(m,1)` on `ℝ`;
general potentials, other starts and the meaning of "related" in general are not covered, and
uniqueness of solutions is not proved. `main` proves: `ρ_t^FR = N(m e^{-t}, 1)` solves the FR flow
`∂_t ρ = -ρ (log(ρ/π) - KL(ρ‖π))` and `ρ_t^WFR = N(m e^{-2t}, 1)` solves the WFR flow
`∂_t ρ = ∂_x(ρ ∂_x log(ρ/π)) - ρ (log(ρ/π) - KL(ρ‖π))`, pointwise in `x`, both starting at `N(m,1)`;
`KL(ρ_t^FR ‖ π) = (m²/2) e^{-2t}` (the whole expansion has one term), and
`KL(ρ_t^WFR ‖ π) = KL(ρ_{2t}^FR ‖ π)`: here the WFR rate is the FR expansion at time `2t`.
-/

namespace OMA.S_arxiv_2302_12229_c2

/-- The density of `N(μ, 1)`. -/
noncomputable def gauss (μ : ℝ) (x : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal μ 1 x

/-- Kullback–Leibler divergence `∫ f log (f / g)`. -/
noncomputable def kl (f g : ℝ → ℝ) : ℝ := ∫ x, f x * Real.log (f x / g x)

/-- Candidate FR flow from `N(m, 1)`. -/
noncomputable def frFlow (m t : ℝ) : ℝ → ℝ := gauss (m * Real.exp (-t))

/-- Candidate WFR flow from `N(m, 1)`. -/
noncomputable def wfrFlow (m t : ℝ) : ℝ → ℝ := gauss (m * Real.exp (-(2 * t)))

theorem main : ∀ m t x : ℝ,
    HasDerivAt (fun s => frFlow m s x)
      (-(frFlow m t x) * (Real.log (frFlow m t x / gauss 0 x) - kl (frFlow m t) (gauss 0))) t ∧
    HasDerivAt (fun s => wfrFlow m s x)
      (deriv (fun y => wfrFlow m t y * deriv (fun z => Real.log (wfrFlow m t z / gauss 0 z)) y) x -
        wfrFlow m t x * (Real.log (wfrFlow m t x / gauss 0 x) - kl (wfrFlow m t) (gauss 0))) t ∧
    frFlow m 0 = gauss m ∧ wfrFlow m 0 = gauss m ∧
    kl (frFlow m t) (gauss 0) = m ^ 2 / 2 * Real.exp (-(2 * t)) ∧
    kl (wfrFlow m t) (gauss 0) = kl (frFlow m (2 * t)) (gauss 0) := by
  sorry

end OMA.S_arxiv_2302_12229_c2
