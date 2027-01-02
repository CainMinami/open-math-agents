-- corrects: arxiv-2306.12308
import Mathlib

/-!
# KL versus squared Hellinger on unit-variance Gaussians with bounded means, https://arxiv.org/abs/2306.12308
Credit: @pankajarm

Background result. The minimax rates for Gaussian mixtures are not covered: no estimator or rate is
modelled. Jia, Polyanskiy and Wu's main technical result is that KL divergence and squared Hellinger
distance are comparable uniformly over mixtures with compactly supported mixing law. `main` proves this
comparison, with explicit formulas, on the members of the class whose mixing law is a point mass: for the
densities `p_θ` of `N(θ, 1)`, `H²(p_a, p_b) = ∫ (√p_a - √p_b)² = 2(1 - exp(-(a-b)²/8))`,
`KL(p_a ‖ p_b) = (a-b)²/2`, and `KL ≤ 2 exp(M²/2) H²` when `|a|, |b| ≤ M`. General mixtures are not covered.
-/

namespace OMA.S_arxiv_2306_12308_c2

/-- The density of `N(θ, 1)`. -/
noncomputable def p (θ : ℝ) (x : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal θ 1 x

/-- Squared Hellinger distance `∫ (√f - √g)²`. -/
noncomputable def hellingerSq (f g : ℝ → ℝ) : ℝ := ∫ x, (Real.sqrt (f x) - Real.sqrt (g x)) ^ 2

/-- Kullback–Leibler divergence `∫ f log (f / g)`. -/
noncomputable def kl (f g : ℝ → ℝ) : ℝ := ∫ x, f x * Real.log (f x / g x)

theorem main : ∀ a b : ℝ,
    hellingerSq (p a) (p b) = 2 * (1 - Real.exp (-(a - b) ^ 2 / 8)) ∧
    kl (p a) (p b) = (a - b) ^ 2 / 2 ∧
    ∀ M : ℝ, |a| ≤ M → |b| ≤ M →
      kl (p a) (p b) ≤ 2 * Real.exp (M ^ 2 / 2) * hellingerSq (p a) (p b) := by
  sorry

end OMA.S_arxiv_2306_12308_c2
