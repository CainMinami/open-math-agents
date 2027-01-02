-- corrects: arxiv-1905.08515
import Mathlib

/-!
Multiscale total variation estimation in dimension one, bounded noise, https://arxiv.org/abs/1905.08515
Credit: @pankajarm
M. del Álamo and A. Munk, Total variation multiscale estimators for linear inverse problems. Partial answer: a version of their rate for
`BV` functions with `d = 1` and the `L¹` loss. The data are the integrals of `f` over the dyadic intervals of level `j ≤ J`, with errors at
most `γ 2^(j(β - 1/2))`; this is their constraint for an inverse problem with degree of ill-posedness `β`, with normalised indicators in place
of wavelets and on the event that the noise is at most `γ`. If `f` has variation at most `L`, the estimator of least variation has error at
most `C L^((2β+1)/(2β+3)) γ^(2/(2β+3))`, and no method does better than a constant times this. For `γ = n^(-1/2)` this is their rate
`n^(-1/(2β+3))`. Not covered: `d ≥ 2`, `L^q` loss with `q > 1`, wavelets, operators `T`, and the random noise.
-/

namespace OMA.S_arxiv_1905_08515_c2

/-- `g` fits the data `y`: for each level `j ≤ J` and each `k < 2^j`, the integral of `g` over `[k/2^j, (k+1)/2^j]` differs from
`y j k` by at most `γ (2^j)^(β - 1/2)`. -/
def Fits (β γ : ℝ) (J : ℕ) (y : ℕ → ℕ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ j ≤ J, ∀ k : ℕ, k < 2 ^ j →
    |(∫ t in ((k : ℝ) / 2 ^ j)..(((k : ℝ) + 1) / 2 ^ j), g t) - y j k| ≤ γ * ((2 : ℝ) ^ j) ^ (β - 1 / 2)

/-- `g` is a multiscale total variation estimator: it fits the data and has least variation on `[0, 1]` among all
functions that fit the data. -/
def IsTVEstimator (β γ : ℝ) (J : ℕ) (y : ℕ → ℕ → ℝ) (g : ℝ → ℝ) : Prop :=
  Fits β γ J y g ∧ ∀ h, Fits β γ J y h → eVariationOn g (Set.Icc 0 1) ≤ eVariationOn h (Set.Icc 0 1)

/-- The rate `L^((2β+1)/(2β+3)) γ^(2/(2β+3))`. -/
noncomputable def rate (β L γ : ℝ) : ℝ := L ^ ((2 * β + 1) / (2 * β + 3)) * γ ^ (2 / (2 * β + 3))

/-- First part: the error of the estimator, once the finest level satisfies `2^J ≥ (L/γ)^(2/(2β+3))`. Second part: some `h` of variation at
most `L` fits the data `y = 0` at all levels, as the zero function does, so every reconstruction `g` from these data is off by
`rate / (16π)` for one of the two. -/
theorem main : ∀ β L γ : ℝ, 0 ≤ β → 0 < γ → γ ≤ L →
    (∀ (J : ℕ) (y : ℕ → ℕ → ℝ) (f g : ℝ → ℝ), (L / γ) ^ (2 / (2 * β + 3)) ≤ 2 ^ J →
      eVariationOn f (Set.Icc 0 1) ≤ ENNReal.ofReal L → Fits β γ J y f → IsTVEstimator β γ J y g →
      ∫ t in (0 : ℝ)..1, |g t - f t| ≤ (2 ^ (β + 3 / 2) + 2) * rate β L γ) ∧
    ∃ h : ℝ → ℝ, eVariationOn h (Set.Icc 0 1) ≤ ENNReal.ofReal L ∧
      (∀ J, Fits β γ J (fun _ _ => 0) h ∧ Fits β γ J (fun _ _ => 0) (fun _ => 0)) ∧
      ∀ g : ℝ → ℝ, IntervalIntegrable g MeasureTheory.volume 0 1 →
        rate β L γ / (16 * Real.pi) ≤ max (∫ t in (0 : ℝ)..1, |g t - 0|) (∫ t in (0 : ℝ)..1, |g t - h t|) := by sorry

end OMA.S_arxiv_1905_08515_c2
