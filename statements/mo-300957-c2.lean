-- corrects: mo-300957
import Mathlib

/-!
MathOverflow 300957, Random contractions and contractions on the space of measures.
https://mathoverflow.net/questions/300957

The two criteria below concern the one-step laws of F. The second tests only
finite mixtures, with the same constant for all choices of atoms and weights.
The topology on ProbabilityMeasure is the Prokhorov topology by
LevyProkhorov.probabilityMeasureHomeomorph on separable metric spaces.
-/
namespace OMA.S_mo_300957_c2
open MeasureTheory
open scoped BoundedContinuousFunction ENNReal NNReal

noncomputable def rho {S : Type} [MetricSpace S] [MeasurableSpace S]
    (μ ν : ProbabilityMeasure S) : ℝ :=
  levyProkhorovDist (μ : Measure S) (ν : Measure S)

/-- The probability of hitting A from a finite mixture of starting states. -/
noncomputable def hit {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (F : Ω → S → S) (μ : ProbabilityMeasure S)
    (s : Finset S) (A : Set S) : ℝ≥0∞ :=
  ∑ x ∈ s, (P : Measure Ω) {ω | F ω x ∈ A} * (μ : Measure S) {x}

/-- Continuity is equivalent to the Feller condition. Strict contraction is
equivalent to a uniform finite mixture test on the transition probabilities. -/
theorem main : ∀ (S Ω : Type) [MetricSpace S] [CompleteSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Ω → S → S),
    Measurable (Function.uncurry F) →
    ∀ Φ : ProbabilityMeasure S → ProbabilityMeasure S,
    (∀ μ, (Φ μ : Measure S) =
      ((P : Measure Ω).prod (μ : Measure S)).map (Function.uncurry F)) →
    (Continuous Φ ↔ ∀ f : S →ᵇ ℝ,
      Continuous fun x => ∫ ω, f (F ω x) ∂(P : Measure Ω)) ∧
    ((∃ c : ℝ≥0, c < 1 ∧ ∀ μ ν, rho (Φ μ) (Φ ν) ≤ c * rho μ ν) ↔
      ∃ c : ℝ≥0, c < 1 ∧ ∀ (μ ν : ProbabilityMeasure S) (s t : Finset S),
        (μ : Measure S) (s : Set S)ᶜ = 0 → (ν : Measure S) (t : Set S)ᶜ = 0 →
        ∀ (ε : ℝ) (A : Set S), c * rho μ ν < ε → MeasurableSet A →
          hit P F μ s A ≤ hit P F ν t (Metric.thickening ε A) + ENNReal.ofReal ε) := by sorry

end OMA.S_mo_300957_c2
