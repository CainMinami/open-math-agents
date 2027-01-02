-- corrects: mo-263670
import Mathlib

/-!
MathOverflow 263670. We realize the free energy proposed in the author's
answer on compact probability spaces of full support, including normalized
Lebesgue measure on a compact nondegenerate interval. Strict comparison
distinguishes the integral at fixed h from either extremum.
-/
namespace OMA.S_mo_263670_c2
open MeasureTheory Filter Topology

noncomputable def addH (h u v : ℝ) := h * Real.log (Real.exp (u / h) + Real.exp (v / h))

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [Nonempty X]
      [MeasurableSpace X] [OpensMeasurableSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure],
    ∃ I : ℝ → (X → ℝ) → ℝ,
      (∀ h : ℝ, h ≠ 0 → ∀ f : X → ℝ, Continuous f →
        I h f = h * Real.log (∫ x, Real.exp (f x / h) ∂μ) ∧
        (∀ c : ℝ, I h (fun _ => c) = c) ∧
        (∀ c : ℝ, I h (fun x => c + f x) = c + I h f) ∧
        (∀ g : X → ℝ, Continuous g →
          I h (fun x => addH h (f x) (g x)) = addH h (I h f) (I h g)) ∧
        (∀ g : X → ℝ, Continuous g → (∀ x, f x ≤ g x) →
          (∃ x, f x < g x) → I h f < I h g)) ∧
      (∀ f : X → ℝ, Continuous f → ∃ a b : X,
        (∀ x, f a ≤ f x ∧ f x ≤ f b) ∧
        (∀ h : ℝ, h ≠ 0 → f a < f b → f a < I h f ∧ I h f < f b) ∧
        Tendsto (fun h => I h f) (𝓝[>] 0) (𝓝 (f b)) ∧
        Tendsto (fun h => I h f) (𝓝[<] 0) (𝓝 (f a))) := by sorry

end OMA.S_mo_263670_c2
