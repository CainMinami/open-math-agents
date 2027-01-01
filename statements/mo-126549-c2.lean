-- corrects: mo-126549
import Mathlib

/-!
MathOverflow 126549. Can the density of X alone give a vanishing upper
bound for small positive ε? The bound and its range of validity may depend
on β, a and the fixed density, uniformly over all admissible couplings.
We ask even for smooth densities. The answer is negative.
-/
namespace OMA.S_mo_126549_c2
open MeasureTheory Set Filter
open scoped Topology ContDiff

def SmoothPDF {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → ℝ) (f : ℝ → ℝ) : Prop :=
  Measurable Z ∧ ContDiff ℝ ∞ f ∧ (∀ t, 0 ≤ f t) ∧
    ∀ S : Set ℝ, MeasurableSet S → P.real (Z ⁻¹' S) = ∫ t in S, f t

theorem main : ∀ β a : ℝ, 1 < β → 0 < a → ∀ fX : ℝ → ℝ,
    ∃ B : ℝ → ℝ, Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {Ω : Type} [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ) (fY : ℝ → ℝ),
        SmoothPDF P X fX → SmoothPDF P Y fY →
        (∀ᵐ w ∂P, 0 ≤ X w ∧ X w ≤ Y w ∧ Y w ≤ β * X w) →
        (∫ t in Icc a (a * (1 + ε)), fY t) ≤ B ε := by sorry

end OMA.S_mo_126549_c2
