-- corrects: mo-234787
import Mathlib

/-!
# Limit of stopping times (MathOverflow 234787)

We give a negative answer for the raw natural filtration, with the literal
stopping time property (not existence of an almost surely equal version).
Work on the full canonical continuous path space with coordinate process B.
We prove the counterexample for EVERY probability law on this space. In
particular one may take the law of any continuous semimartingale, including
a Markov diffusion or standard Brownian motion. The process and its law stay
fixed while the times are chosen. No assertion concerns the usual augmentation.

The compact interval gives the uniform topology on paths. Times are included
in the nonnegative reals for the bounded continuous tests.
-/

namespace OMA.S_mo_234787_c2

open MeasureTheory Filter Topology
open scoped NNReal

abbrev Time (T : ℝ≥0) := Set.Icc (0 : ℝ≥0) T
abbrev Path (T : ℝ≥0) := C(Time T, ℝ)

variable {T : ℝ≥0}

noncomputable instance pathMeas : MeasurableSpace (Path T) := borel _
instance pathBorel : BorelSpace (Path T) := ⟨rfl⟩

def B (t : Time T) (ω : Path T) : ℝ := ω t

noncomputable def history (T : ℝ≥0) : Filtration (Time T) (inferInstance : MeasurableSpace (Path T)) :=
  Filtration.natural (β := fun _ => ℝ) B
    (fun t => (continuous_eval_const t : Continuous (B t)).stronglyMeasurable)

def Stops (τ : Path T → Time T) : Prop :=
  IsStoppingTime (history T) (fun ω => (τ ω : WithTop (Time T)))

theorem main : ∀ (T : ℝ≥0), 0 < T → ∀ (P : Measure (Path T)) [IsProbabilityMeasure P],
    ∃ (σ : ℕ → Path T → Time T) (τ : Path T → Time T),
      (∀ n, Measurable (σ n) ∧ Stops (σ n)) ∧ Measurable τ ∧
      (∀ F : BoundedContinuousFunction (Path T × ℝ≥0) ℝ,
        Tendsto (fun n => ∫ ω, F (ω, (σ n ω).val) ∂P) atTop
          (𝓝 (∫ ω, F (ω, (τ ω).val) ∂P))) ∧
      ¬ Stops τ := by sorry

end OMA.S_mo_234787_c2
