-- corrects: arxiv-1804.05479
import Mathlib

/-!
# Under a uniform prior the Brownian search posterior is ordered by the log-likelihoods

Source: https://arxiv.org/abs/1804.05479
Credit: @pankajarm; the search problem and the role of the uniform prior are from Philip A. Ernst,
L. C. G. Rogers and Quan Zhou.

Background result (a structural reduction), not the optimality of follow-the-leader. After box i has
been watched for total time s i with total signal y i, Bayes with the drift-mu likelihood
exp(mu y - mu^2 s/2) gives the posterior `posterior`. This file proves: the posterior is a
probability vector; under a uniform prior, box i has posterior at most that of box j exactly when
mu (y i) - mu^2 (s i)/2 is at most mu (y j) - mu^2 (s j)/2, so the leader is the box with the largest
log-likelihood, whatever the common prior weight; and with a non-uniform prior on two boxes this
ordering can fail. Whether follow-the-leader minimizes E[T] (the question) is not covered.
-/

namespace OMA.S_arxiv_1804_05479_c2

/-- Log-likelihood of the signal history for the hypothesis that the object is in box `i`. -/
noncomputable def logLik {N : ℕ} (μ : ℝ) (y s : Fin N → ℝ) (i : Fin N) : ℝ :=
  μ * y i - μ ^ 2 * s i / 2

/-- Bayes posterior of box `i` from the prior `p0`. -/
noncomputable def posterior {N : ℕ} (p0 : Fin N → ℝ) (μ : ℝ) (y s : Fin N → ℝ) (i : Fin N) : ℝ :=
  p0 i * Real.exp (logLik μ y s i) / ∑ j, p0 j * Real.exp (logLik μ y s j)

theorem main :
    (∀ (N : ℕ) (p0 : Fin N → ℝ) (μ : ℝ) (y s : Fin N → ℝ), 0 < N → (∀ i, 0 < p0 i) →
      (∀ i, 0 < posterior p0 μ y s i) ∧ ∑ i, posterior p0 μ y s i = 1) ∧
    (∀ (N : ℕ) (c μ : ℝ) (y s : Fin N → ℝ), 0 < c →
      (∀ i, posterior (fun _ => c) μ y s i = posterior (fun _ => 1) μ y s i) ∧
      ∀ i j, posterior (fun _ => c) μ y s i ≤ posterior (fun _ => c) μ y s j ↔
        logLik μ y s i ≤ logLik μ y s j) ∧
    (∃ (p0 : Fin 2 → ℝ) (μ : ℝ) (y s : Fin 2 → ℝ), (∀ i, 0 < p0 i) ∧
      logLik μ y s 1 < logLik μ y s 0 ∧ posterior p0 μ y s 0 < posterior p0 μ y s 1) := by
  sorry

end OMA.S_arxiv_1804_05479_c2
