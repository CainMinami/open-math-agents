-- corrects: mo-371759
import Mathlib

/-!
MathOverflow 371759. Compare two sequences of estimates of the same signal.
A pathwise guarantee survives sample-dependent choices of late observations.
For convergence in probability one can recover simultaneous pathwise convergence
after deterministic extraction. Even matching all single-time error tails
does not guarantee eventual silence of a threshold alarm on the full sequence.
-/
namespace OMA.S_mo_371759_c2
open MeasureTheory Filter Topology

theorem main :
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A B : ℕ → Ω → ℝ) (X : Ω → ℝ), (∀ n, Measurable (A n)) →
      (∀ n, Measurable (B n)) → Measurable X →
      (∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop (𝓝 (X ω))) →
      TendstoInMeasure μ B atTop X →
      TendstoInMeasure μ A atTop X ∧
      (∀ᵐ ω ∂μ, ∀ s : ℕ → ℕ, Tendsto s atTop atTop →
        Tendsto (fun n => A (s n) ω) atTop (𝓝 (X ω))) ∧
      (∀ s : ℕ → ℕ, StrictMono s → ∃ t : ℕ → ℕ, StrictMono t ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n => A (s (t n)) ω) atTop (𝓝 (X ω)) ∧
          Tendsto (fun n => B (s (t n)) ω) atTop (𝓝 (X ω)))) ∧
    (∃ (μ : Measure ℝ) (A B : ℕ → ℝ → ℝ), IsProbabilityMeasure μ ∧
      (∀ n, Measurable (A n) ∧ Measurable (B n)) ∧
      (∀ n ε, μ {x | ε ≤ edist (A n x) 0} = μ {x | ε ≤ edist (B n x) 0}) ∧
      TendstoInMeasure μ A atTop (fun _ => 0) ∧
      TendstoInMeasure μ B atTop (fun _ => 0) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => A n x) atTop (𝓝 0) ∧
        (∀ᶠ n in atTop, A n x = 0) ∧ (∃ᶠ n in atTop, B n x = 1) ∧
        ¬ Tendsto (fun n => B n x) atTop (𝓝 0)) := by sorry

end OMA.S_mo_371759_c2
