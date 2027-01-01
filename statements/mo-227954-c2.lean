-- corrects: mo-227954
import Mathlib

open MeasureTheory Set

namespace OMA.S_mo_227954_c2

/-- Upper Lebesgue integral via integrable majorants. This agrees with the ordinary
integral for integrable functions and assigns +∞ when no integrable majorant exists. -/
noncomputable def upperIntegral (μ : Measure ℝ) (f : ℝ → ℝ) : EReal :=
  ⨅ h : {h : ℝ → ℝ // Integrable h μ ∧ f ≤ᵐ[μ] h}, (((∫ t, h.val t ∂μ) : ℝ) : EReal)

/-- Interchange on a finite time interval for a Carathéodory cost on a nonempty
compact control set. The first formula uses the upper integral since Carathéodory
regularity alone does not imply integrability. The second gives the ordinary
Lebesgue formula whenever every measurable control has integrable cost. -/
theorem main : ∀ (n : ℕ) (U : Set (Fin n → ℝ)), U.Nonempty → IsCompact U →
    ∀ (a b : ℝ), a ≤ b → ∀ (g : ℝ → U → ℝ),
    let μ := volume.restrict (Icc a b)
    let C := {u : ℝ → U // Measurable u}
    let m := fun t => ⨅ x : U, g t x
    let cost := fun (u : C) (t : ℝ) => g t (u.val t)
    (∀ x, AEMeasurable (fun t => g t x) μ) →
    (∀ᵐ t ∂μ, Continuous (g t)) →
    (⨅ u : C, upperIntegral μ (cost u)) = upperIntegral μ m ∧
    ((∀ u : C, Integrable (cost u) μ) →
      Integrable m μ ∧ (⨅ u : C, ∫ t, cost u t ∂μ) = ∫ t, m t ∂μ) := by
  sorry

end OMA.S_mo_227954_c2
