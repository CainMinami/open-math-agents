-- corrects: arxiv-1807.05741
import Mathlib

/-!
# Wasserstein-p distances on the line: monotonicity in p, the reduction behind Fang's conjecture

Source: https://arxiv.org/abs/1807.05741
Credit: @pankajarm; the source is by Xiao Fang (Wasserstein-2 bounds in normal approximation under
local dependence), who proves a W_2 bound and conjectures W_p bounds for every positive integer p.

Background result, not the conjecture. For probability measures on the real line we define
W_p(μ, ν) as the infimum, over all couplings π of μ and ν, of the L^p norm of x - y under π
(values in [0, ∞], p in [0, ∞]). The theorem proves: W_p(μ, ν) ≤ W_q(μ, ν) whenever p ≤ q, the
distance vanishes on the diagonal, and it is symmetric. So a W_q bound of the conjectured form
implies the same bound for every p ≤ q (for instance the source's W_2 theorem gives its W_1 bound).
The W_p bounds for sums of locally dependent variables themselves are not covered.
-/

namespace OMA.S_arxiv_1807_05741_c2

open MeasureTheory

/-- The couplings of `μ` and `ν`: measures on the plane with marginals `μ` and `ν`. -/
def Coupling (μ ν : Measure ℝ) : Set (Measure (ℝ × ℝ)) :=
  {π | π.map Prod.fst = μ ∧ π.map Prod.snd = ν}

/-- The Wasserstein-p distance: the infimum over couplings of the L^p norm of `x - y`. -/
noncomputable def W (p : ENNReal) (μ ν : Measure ℝ) : ENNReal :=
  ⨅ π ∈ Coupling μ ν, eLpNorm (fun z : ℝ × ℝ => z.1 - z.2) p π

theorem main :
    ∀ (μ ν : Measure ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      (∀ p q : ENNReal, p ≤ q → W p μ ν ≤ W q μ ν) ∧
      (∀ p : ENNReal, W p μ μ = 0) ∧
      (∀ p : ENNReal, W p μ ν = W p ν μ) := by
  sorry

end OMA.S_arxiv_1807_05741_c2
