-- corrects: arxiv-1803.03469
import Mathlib

/-!
# Repeated measurements identify what one noisy measurement cannot

Source: https://arxiv.org/abs/1803.03469
Credit: @pankajarm; the question is due to Devavrat Shah and Dogyoon Song.

The source conjectures, informally, that deconvolution with repeated measurements (and collective
deconvolution) with unknown noise law is intrinsically much easier than ordinary deconvolution.
This is a partial answer for second moments: (1) with two measurements `X + e₁`, `X + e₂` and
pairwise independent `X, e₁, e₂` in `L²`, the covariance of the measurements equals `Var X`,
whatever the noise laws; (2) with one measurement and unknown noise this fails: for every
`s ≤ v`, a latent `N(0, s)` plus noise `N(0, v - s)` gives the same law `N(0, v)`, while the latent
variance `s` is arbitrary. Rates, minimax bounds and the seriation link of the source are not
covered.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_arxiv_1803_03469_c2

theorem main :
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X e₁ e₂ : Ω → ℝ), MemLp X 2 P → MemLp e₁ 2 P → MemLp e₂ 2 P →
      IndepFun X e₁ P → IndepFun X e₂ P → IndepFun e₁ e₂ P →
      cov[X + e₁, X + e₂; P] = Var[X; P]) ∧
    (∀ s v : ℝ≥0, s ≤ v →
      gaussianReal 0 s ∗ gaussianReal 0 (v - s) = gaussianReal 0 v ∧
      Var[id; gaussianReal 0 s] = s) := by
  sorry

end OMA.S_arxiv_1803_03469_c2
