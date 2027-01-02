-- corrects: mo-300957-c2
import Mathlib

/-!
MathOverflow 300957: Random contractions and contractions on the space of measures.
https://mathoverflow.net/questions/300957

The source asks two questions about the Markov pushforward operator `Φ` of a
random self-map `F` on a complete separable metric space `S`, with probability
measures endowed with the Levy-Prokhorov metric `rho`:
1. What conditions on `F` ensure that `Φ` is continuous?
2. What conditions on `F` ensure that `Φ` is a contraction on probability measures?

The first equivalence below (continuity of `Φ` iff the Feller condition on the
one-step laws of `F`) is reused from `mo-300957-c2`. The previous edition
characterized contraction only by unfolding the Prokhorov inequality on finitely
supported probability measures.

This edition replaces that criterion with a pointwise four-point characterization
in terms of the one-step transition probabilities `transitionProb P F x A` of `F`
and the metric on `S`, with no probability measures or Prokhorov metric on the
right-hand side: for every `c ≥ 0` (and in particular for strict contractions
`c < 1`), `Φ` is `c`-Lipschitz in the Prokhorov metric iff at every scale
`δ ∈ (0, 1]`, the `(1 - δ)`-weighted local discrepancy across pairs at distance
at most `δ` plus the `δ`-weighted global discrepancy across arbitrary pairs is at
most `ε` for all `ε > c * δ`. This exposes why both spatial contraction and
global mixing are needed for `Φ` to contract the Prokhorov metric.
-/
namespace OMA.S_mo_300957_c3
open MeasureTheory
open scoped BoundedContinuousFunction ENNReal NNReal

noncomputable def rho {S : Type} [MetricSpace S] [MeasurableSpace S]
    (μ ν : ProbabilityMeasure S) : ℝ :=
  levyProkhorovDist (μ : Measure S) (ν : Measure S)

/-- The one-step transition probability that `F` sends `x` into `A`. -/
noncomputable def transitionProb {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (F : Ω → S → S) (x : S) (A : Set S) : ℝ :=
  (P : Measure Ω).real {ω | F ω x ∈ A}

/-- Continuity of `Φ` is equivalent to the Feller property for `F`. For every
`c ≥ 0` (in particular for contraction factors `c < 1`), `Φ` is `c`-Lipschitz in
the Prokhorov metric if and only if the `(1 - δ)`-weighted local transition
discrepancy on pairs at distance at most `δ` plus the `δ`-weighted global
transition discrepancy is at most `ε` for every `δ ∈ (0, 1]`, `ε > c * δ`, and
Borel set `A`. -/
theorem main : ∀ (S Ω : Type) [MetricSpace S] [CompleteSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Ω → S → S),
    Measurable (Function.uncurry F) →
    ∀ Φ : ProbabilityMeasure S → ProbabilityMeasure S,
    (∀ μ, (Φ μ : Measure S) =
      ((P : Measure Ω).prod (μ : Measure S)).map (Function.uncurry F)) →
    (Continuous Φ ↔ ∀ f : S →ᵇ ℝ,
      Continuous fun x => ∫ ω, f (F ω x) ∂(P : Measure Ω)) ∧
    (∀ c : ℝ≥0,
      (∀ μ ν, rho (Φ μ) (Φ ν) ≤ c * rho μ ν) ↔
        ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
        ∀ (ε : ℝ), (c : ℝ) * δ < ε →
        ∀ (A : Set S), MeasurableSet A →
        ∀ (x₁ y₁ x₂ y₂ : S), dist x₁ y₁ ≤ δ →
          (1 - δ) * (transitionProb P F x₁ A -
            transitionProb P F y₁ (Metric.thickening ε A)) +
          δ * (transitionProb P F x₂ A -
            transitionProb P F y₂ (Metric.thickening ε A)) ≤ ε) := by sorry

end OMA.S_mo_300957_c3
