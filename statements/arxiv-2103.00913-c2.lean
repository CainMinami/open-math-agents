-- corrects: arxiv-2103.00913
import Mathlib

/-!
Stein kernels for q-moment measures and new bounds for the rate of convergence in the central limit theorem,
https://arxiv.org/abs/2103.00913

Question (abstract): for an isotropic law rho^(-alpha) dx on R^d, alpha > d + 1, with rho uniformly convex, the
paper gives a rate c sqrt(d/n) in the central limit theorem (Wasserstein distance). "The general case (i.e., rho is
only convex and continuous) remains open."

Counterexample (p = 2, d = 1): for rho(x) = (2/3)^(1/4) (1 + |x|) and alpha = 4 the law is isotropic (mean 0,
variance 1, so every W_2 distance below is finite), yet for every constant C the distance W_2 between the normalised
sum of n independent copies and the standard Gaussian exceeds C sqrt(1/n) for all large n. So the rate
sqrt(d/n) fails under convexity and continuity alone, even with a constant depending on the law.

`main` states that such rho and alpha exist; the values above are the ones used in the proof.

Scope: this settles the question as literally stated (alpha > d + 1 is the only condition on alpha).
The mechanism is the heavy tail (infinite fourth moment), not the lack of uniform convexity: the same heuristic
suggests that the rate also fails for some uniformly convex rho, for example multiples of 1 + x^2 (rescaled to
variance 1) with 2 < alpha < 5/2, against the theorem claimed in the source; this is not proved here. The source
was withdrawn from arXiv, with the comment that it is an internal draft containing mistakes. What stays open:
convex rho with alpha large enough for
fourth moments to be finite, and d > 1 (not treated here). The parent was refuted through the order p = 4, where
the distance is infinite already for n = 1; here the order is p = 2. We did not check whether this is in the
literature.
Model: `W2` is the square root of the infimum over couplings of the integral of (x-y)^2, in [0, infinity].
Credit: @pankajarm
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace OMA.S_arxiv_2103_00913_c2

/-- The law of `n^(-1/2) (X_1 + ... + X_n)` for independent `X_i` of law `μ`. -/
noncomputable def normalizedSumLaw (μ : Measure ℝ) (n : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin n => μ)).map (fun x => (Real.sqrt n)⁻¹ * ∑ i, x i)

/-- The Wasserstein distance of order 2. -/
noncomputable def W2 (μ ν : Measure ℝ) : ℝ≥0∞ :=
  (⨅ (π : Measure (ℝ × ℝ)) (_ : π.map Prod.fst = μ ∧ π.map Prod.snd = ν),
    ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂π) ^ (1 / 2 : ℝ)

/-- The measure `ρ^(-a) dx`. -/
noncomputable def powerLaw (ρ : ℝ → ℝ) (a : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (ρ x ^ (-a))

theorem main : ∃ (ρ : ℝ → ℝ) (a : ℝ), Continuous ρ ∧ ConvexOn ℝ Set.univ ρ ∧ (∀ x, 0 < ρ x) ∧ 1 + 1 < a ∧
    IsProbabilityMeasure (powerLaw ρ a) ∧ MemLp id 2 (powerLaw ρ a) ∧
    ∫ x, x ∂(powerLaw ρ a) = 0 ∧ ∫ x, x ^ 2 ∂(powerLaw ρ a) = 1 ∧
    ∀ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (C * Real.sqrt (1 / n)) < W2 (normalizedSumLaw (powerLaw ρ a) n) (gaussianReal 0 1) := by
  sorry

end OMA.S_arxiv_2103_00913_c2
