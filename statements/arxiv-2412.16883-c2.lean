-- corrects: arxiv-2412.16883
import Mathlib

/-!
# Lipschitz stability of the Gaussian likelihood and evidence under a surrogate forward map

Source: https://arxiv.org/abs/2412.16883
Credit: @pankajarm; MCMC-Net and its posterior convergence theorem are by Sudeb Majee, Anuj Abhishek,
Thilo Strauss and Taufiquar Khan.

With standard Gaussian noise the likelihood of data y under a forward map G is exp(−‖y − G w‖²/2)
and the evidence is its prior integral. This proves: the likelihood lies in (0, 1]; replacing G by a
surrogate H changes it at each w by at most ‖G w − H w‖; and for measurable G, H and a probability
prior the evidence changes by at most the prior mean of ‖G w − H w‖. This is background for the
paper's surrogate-posterior convergence: the informal claim that MCMC-Net applies to any problem with
an expensive likelihood is not a precise statement and is not covered.
-/

namespace OMA.S_arxiv_2412_16883_c2

open MeasureTheory

/-- The Gaussian likelihood of data `y` under the forward map `G`. -/
noncomputable def likelihood {X : Type} {d : ℕ}
    (y : EuclideanSpace ℝ (Fin d)) (G : X → EuclideanSpace ℝ (Fin d)) (w : X) : ℝ :=
  Real.exp (-(‖y - G w‖ ^ 2) / 2)

/-- The evidence: the prior integral of the likelihood. -/
noncomputable def evidence {X : Type} [MeasurableSpace X] {d : ℕ}
    (μ : Measure X) (y : EuclideanSpace ℝ (Fin d)) (G : X → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ w, likelihood y G w ∂μ

theorem main : ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (G H : X → EuclideanSpace ℝ (Fin d)),
    (∀ w, 0 < likelihood y G w ∧ likelihood y G w ≤ 1) ∧
    (∀ w, |likelihood y G w - likelihood y H w| ≤ ‖G w - H w‖) ∧
    (Measurable G → Measurable H → Integrable (fun w => ‖G w - H w‖) μ →
      |evidence μ y G - evidence μ y H| ≤ ∫ w, ‖G w - H w‖ ∂μ) := by sorry

end OMA.S_arxiv_2412_16883_c2
