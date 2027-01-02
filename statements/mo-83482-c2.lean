-- corrects: mo-83482
import Mathlib

/-!
MathOverflow 83482, equation (1), càdlàg version question.
Right continuity alone gives indistinguishability. Even the proposed
elementary process on [0,1) can fail to have such a version, with
continuous observations t ↦ t * 1_F. No stopping-time identity is assumed.
-/
namespace OMA.S_mo_83482_c2

open MeasureTheory Set

variable {Ω : Type} [MeasurableSpace Ω]

def Version (μ : Measure Ω) (X Y Z : ℝ → Ω → ℝ) : Prop :=
  (∀ t, Measurable (Z t)) ∧
  (∀ t, Z t =ᵐ[μ] μ[X t | MeasurableSpace.comap (Y t) Real.measurableSpace]) ∧
  ∀ᵐ ω ∂μ, ∀ t : ℝ, ContinuousWithinAt (fun s => Z s ω) (Ici t) t

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    (∀ X Y Z W : ℝ → Ω → ℝ, (∀ t, Integrable (X t) μ) → (∀ t, Measurable (Y t)) →
      Version μ X Y Z → Version μ X Y W → ∀ᵐ ω ∂μ, ∀ t, Z t ω = W t ω) ∧
    (∀ F : Set Ω, MeasurableSet F → 0 < μ.real F → μ.real F < 1 →
      let B := F.indicator (fun _ => (1 : ℝ))
      let X := fun t : ℝ => if t ∈ Ico (0 : ℝ) 1 then B else (fun _ => 0)
      let Y := fun (t : ℝ) (ω : Ω) => t * B ω
      (∀ t, Integrable (X t) μ ∧ Measurable (Y t)) ∧
      (∀ ω, Continuous (fun t => Y t ω)) ∧
      ¬ ∃ Z, Version μ X Y Z) := by
  sorry

end OMA.S_mo_83482_c2
