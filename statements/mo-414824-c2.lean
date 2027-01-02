-- corrects: mo-414824
import Mathlib

namespace OMA.S_mo_414824_c2

open MeasureTheory
open scoped NNReal ENNReal

def HajlaszW {X : Type} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (s : ℝ) (u : X → ℝ) : Prop :=
  Integrable u μ ∧ ∃ g : X → ℝ, Integrable g μ ∧ (∀ x, 0 ≤ g x) ∧
    ∃ N : Set X, μ N = 0 ∧ ∀ x ∉ N, ∀ y ∉ N,
      dist (u x) (u y) ≤ (g x + g y) * dist x y ^ s

def Factors {X Y : Type} [MetricSpace X] [MeasurableSpace X] [MetricSpace Y]
    (μ : Measure X) (s : ℝ) (f : X → Y) (k : ℕ) (L : ℝ≥0) : Prop :=
  ∃ (u : X → (Fin k → ℝ)) (v : Set.range u → Y),
    Measurable u ∧ (∀ i, HajlaszW μ s (fun x => u x i)) ∧
    LipschitzWith L v ∧ ∀ x, v (Set.rangeFactorization u x) = f x

def HolderExhaustion {X Y : Type} [MetricSpace X] [MeasurableSpace X] [MetricSpace Y]
    (μ : Measure X) (s : ℝ) (f : X → Y) : Prop :=
  ∃ E : ℝ → Set X, Monotone E ∧ (∀ n, MeasurableSet (E n)) ∧
    (∫⁻ t in Set.Ioi (0 : ℝ), μ (E t)ᶜ) < ∞ ∧
    ∀ t, 0 < t → ∀ x ∈ E t, ∀ y ∈ E t, dist (f x) (f y) ≤ t * dist x y ^ s

/-- MathOverflow 414824. A criterion in the first-moment case, with the
target distance integrated against the source measure. The target measure
plays no role. Continuous thresholds allow infinite source measure.
Necessity holds for every target. For a target admitting a bi-Lipschitz chart
into finite-dimensional real space (sup norm), the criterion suffices with
the inverse chart bound as decoder constant. -/
theorem main :
  ∀ (X Y : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) (s : ℝ) (f : X → Y),
    0 < s → Measurable f →
    ((∃ k L, Factors μ s f k L) → HolderExhaustion μ s f) ∧
    (∀ (y₀ : Y), Integrable (fun x => dist (f x) y₀) μ →
      ∀ (k : ℕ) (A B : ℝ≥0) (e : Y → Fin k → ℝ),
      LipschitzWith A e → AntilipschitzWith B e →
      HolderExhaustion μ s f → Factors μ s f k B) := by sorry

end OMA.S_mo_414824_c2
