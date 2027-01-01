-- corrects: mo-457054
import Mathlib

/-!
https://mathoverflow.net/questions/457054

Question 3. Does boundedness in the initial point
give the C_b property and rule out the C₀ property?

We use real, time-homogeneous Markov families. The weak Itô formulation
uses the two compensated coordinate martingales in the natural filtration
(the true martingale case). Zero volatility is allowed, as in the source.
No uniqueness or regularity in the initial state is stipulated.
Boundedness at each positive time allows a random envelope.
We separate the universal obstruction to C₀ from the proposed C_b implication.
-/
namespace OMA.S_mo_457054_c2
open MeasureTheory Filter Topology

variable {Ω : Type} [MeasurableSpace Ω]

noncomputable def P (μ : Measure Ω) (X : ℝ → ℝ → Ω → ℝ)
    (t : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ w, f (X x t w) ∂μ

def BoundedAt (μ : Measure Ω) (X : ℝ → ℝ → Ω → ℝ) (t : ℝ) :=
  ∃ R : Ω → ℝ, Measurable R ∧ ∀ᵐ w ∂μ, ∀ x, |X x t w| ≤ R w

def past (Y : ℝ → Ω → ℝ) (t : ℝ) : MeasurableSpace Ω :=
  ⨆ s ∈ Set.Icc 0 t, MeasurableSpace.comap (Y s) inferInstance

def mart (μ : Measure Ω) (Y M : ℝ → Ω → ℝ) :=
  (∀ t, 0 ≤ t → Integrable (M t) μ ∧ Measurable[past Y t] (M t)) ∧
  ∀ s t, 0 ≤ s → s ≤ t → ∀ A, MeasurableSet[past Y s] A →
    ∫ w in A, M t w ∂μ = ∫ w in A, M s w ∂μ

def Ito (μ : Measure Ω) (X : ℝ → ℝ → Ω → ℝ) :=
  (∀ t, 0 ≤ t → Measurable (Function.uncurry (fun x => X x t))) ∧
  (∀ x, ∀ᵐ w ∂μ, X x 0 w = x ∧ ContinuousOn (fun t => X x t w) (Set.Ici 0)) ∧
  (∀ x s t, 0 ≤ s → 0 ≤ t → ∀ A, MeasurableSet[past (X x) s] A →
    ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ y, |f y| ≤ C) →
      ∫ w in A, f (X x (s+t) w) ∂μ = ∫ w in A, P μ X t f (X x s w) ∂μ) ∧
  ∃ b σ : ℝ → ℝ, Measurable b ∧ Measurable σ ∧ ∀ x,
    (∀ t, 0 ≤ t → ∀ᵐ w ∂μ,
      IntervalIntegrable (fun u => b (X x u w)) volume 0 t ∧
      IntervalIntegrable (fun u => (σ (X x u w))^2) volume 0 t) ∧
    let M := fun t w => X x t w - x - ∫ u in (0 : ℝ)..t, b (X x u w)
    mart μ (X x) M ∧
    mart μ (X x) (fun t w => (M t w)^2 - ∫ u in (0 : ℝ)..t, (σ (X x u w))^2)

theorem main :
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℝ → ℝ → Ω → ℝ), (∀ x t, 0 ≤ t → Measurable (X x t)) →
      ∀ t, 0 < t → BoundedAt μ X t →
      ∃ f : ℝ → ℝ, Continuous f ∧ Tendsto f (cocompact ℝ) (𝓝 0) ∧
        ¬ Tendsto (P μ X t f) (cocompact ℝ) (𝓝 0)) ∧
    ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℝ → ℝ → Ω → ℝ), Ito μ X → (∀ t, 0 < t → BoundedAt μ X t) →
      ∀ t, 0 ≤ t → ∀ f : ℝ → ℝ, Continuous f → (∃ C, ∀ y, |f y| ≤ C) →
        Continuous (P μ X t f) ∧ ∃ C, ∀ y, |P μ X t f y| ≤ C) := by sorry

end OMA.S_mo_457054_c2
