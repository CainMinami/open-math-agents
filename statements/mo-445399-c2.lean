-- corrects: mo-445399
import Mathlib

/-!
For finite Borel measures, Fourier decay is equivalent to equidistribution
of the projections modulo one, with Haar measure scaled by the total mass.
We use the positive exponential convention and frequencies in cycles.
https://mathoverflow.net/questions/445399
-/
namespace OMA.S_mo_445399_c2

open MeasureTheory Filter AddCircle
open scoped Topology RealInnerProductSpace

theorem main : ∀ (d : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))), IsFiniteMeasure μ →
    (Tendsto (fun ξ => ∫ x, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (⟪ξ, x⟫ : ℂ)) ∂μ) (cocompact _) (𝓝 0) ↔
    ∀ f : C(AddCircle (1 : ℝ), ℂ),
      Tendsto (fun ξ => ∫ x, f (⟪ξ, x⟫ : AddCircle (1 : ℝ)) ∂μ)
        (cocompact _) (𝓝 (μ.real Set.univ • ∫ t, f t ∂haarAddCircle))) := by sorry

end OMA.S_mo_445399_c2
