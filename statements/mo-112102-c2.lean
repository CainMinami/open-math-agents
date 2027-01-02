-- corrects: mo-112102
import Mathlib

/-!
MathOverflow 112102. The transition density is written f a b x y.
The event identity below conditions on the entire natural history through a.
As in the question we require a stochastic process and a well-defined random
path integral. Joint measurability in time and sample is an extra assumption.
-/

namespace OMA.S_mo_112102_c2

open MeasureTheory Set
open scoped ENNReal

abbrev history {Ω : Type} (X : ℝ → Ω → ℝ) (a : ℝ) : MeasurableSpace Ω :=
  ⨆ t ∈ Icc 0 a, ((inferInstance : MeasurableSpace ℝ).comap (X t))

noncomputable def area {Ω : Type} (T : ℝ) (X : ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ t in Icc 0 T, X t ω

def MarkovDensity {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : ℝ) (X : ℝ → Ω → ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℝ≥0∞) : Prop :=
  ∀ a b, 0 ≤ a → a < b → b ≤ T →
    Measurable (fun p : ℝ × ℝ => f a b p.1 p.2) ∧
    (∀ x, (∫⁻ y, f a b x y) = 1) ∧
    ∀ A : Set Ω, MeasurableSet[history X a] A →
      ∀ B : Set ℝ, MeasurableSet B →
        μ (A ∩ X b ⁻¹' B) = ∫⁻ ω in A, (∫⁻ y in B, f a b (X a ω) y) ∂μ

theorem main :
    ∀ (T x₀ : ℝ), 0 < T → ∀ f : ℝ → ℝ → ℝ → ℝ → ℝ≥0∞,
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : ℝ → Ω → ℝ),
        (∀ ω, X 0 ω = x₀) →
        (∀ t ∈ Icc 0 T, Measurable (X t)) →
        MarkovDensity μ T X f →
        (∀ᵐ ω ∂μ, IntegrableOn (fun t => X t ω) (Icc 0 T)) →
        Measurable (area T X) →
        μ.map (area T X) = volume.withDensity g := by sorry

end OMA.S_mo_112102_c2
