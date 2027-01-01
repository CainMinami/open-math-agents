-- corrects: mo-364876
import Mathlib

/-!
# A counterexample to the weak sample mean strong law
MathOverflow 364876 asks about empirical convergence to the weak mean.
Even with a finite weak mean, the empirical weak means can be almost
surely unbounded along every tail. We address the strong law question.
-/

namespace OMA.S_mo_364876_c2

open MeasureTheory ProbabilityTheory Filter

noncomputable def tailValues {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) : Set ℝ :=
  {v | ∃ t : ℝ, 0 < t ∧ v = t * P.real {ω | t ≤ Y ω}}

open scoped Classical in
noncomputable def weakSampleMean {Ω : Type} (X : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ t : ℝ, 0 < t ∧
    v = t * ((Finset.range n).filter (fun i => t ≤ X i ω)).card / n}

/-- The population supremum is exactly one, yet the empirical statistic
exceeds each natural bound infinitely often almost surely. -/
theorem main :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (X i)) ∧ (∀ i ω, 0 ≤ X i ω) ∧
      iIndepFun X P ∧ (∀ i, IdentDistrib (X i) (X 0) P P) ∧
      IsLUB (tailValues P (X 0)) 1 ∧
      ∀ᵐ ω ∂P, (¬ Tendsto (weakSampleMean X ω) atTop (nhds 1)) ∧
        ∀ k : ℕ, ∃ᶠ n in atTop, (k : ℝ) < weakSampleMean X ω n := by sorry

end OMA.S_mo_364876_c2
