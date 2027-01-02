-- corrects: mo-318814
import Mathlib

/-!
# Characterization of continuous-path stochastic processes by conditional moments

Source: https://mathoverflow.net/questions/318814
Credit: @Aryan-Poonacha, @yhay81

The question asks whether equality of the conditional time integrals
`E[∫_s^T Y_t^k dt | F_s] = E[∫_s^T X_t^k dt | F_s]` for all `s ≤ T` and `k ≥ 0` forces `X` and `Y`
to be almost surely equal at every time `t`.

The parent statement `mo-318814` omitted path continuity, allowing a deterministic one-point
counterexample (`X_t = 1_{t=1}`, `Y_t = 0`) that differed at a single time `t = 1` of Lebesgue
measure zero, trivially leaving all time integrals unchanged.

`main` states the corrected claim with continuous sample paths for both `X` and `Y`.
Not covered: characterization of the conditional law (rather than almost-sure equality of the
processes themselves).
-/

namespace OMA.S_mo_318814_c2

open MeasureTheory ProbabilityTheory
open scoped NNReal MeasureTheory ProbabilityTheory

universe u

noncomputable def powerIntegral {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ)
    (s T : ℝ≥0) (k : ℕ) (ω : Ω) : ℝ :=
  ∫ t in Set.Icc (s : ℝ) (T : ℝ), (Z (Real.toNNReal t) ω) ^ k

def momentsExist {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ (s T : ℝ≥0), s ≤ T → ∀ k : ℕ,
    (∀ᵐ ω ∂μ, IntegrableOn (fun t : ℝ => (Z (Real.toNNReal t) ω) ^ k)
      (Set.Icc (s : ℝ) (T : ℝ)) volume) ∧
    Integrable (powerIntegral Z s T k) μ

theorem main :
    ∀ (Ω : Type u) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F H : Filtration ℝ≥0 m) (X Y : ℝ≥0 → Ω → ℝ),
      F ≤ H → F.IsRightContinuous →
      (∀ (t : ℝ≥0) (N : Set Ω), μ N = 0 → MeasurableSet[F t] N) →
      Adapted H X → Adapted H Y →
      (∀ ω, Continuous (fun t => X t ω)) →
      (∀ ω, Continuous (fun t => Y t ω)) →
      momentsExist μ X → momentsExist μ Y →
      (∀ (s T : ℝ≥0), s ≤ T → ∀ k : ℕ,
        μ[powerIntegral Y s T k | F s] =ᵐ[μ] μ[powerIntegral X s T k | F s]) →
      ∀ t, X t =ᵐ[μ] Y t := by
  sorry

end OMA.S_mo_318814_c2
